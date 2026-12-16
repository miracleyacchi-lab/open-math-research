import os
import asyncio,pathlib,pymupdf,json
from playwright.async_api import async_playwright
r=pathlib.Path('volumes').absolute()
paths=list(sorted(r.glob('[0-9][0-9][0-9].html')))
async def run():
 async with async_playwright() as p:
  browser=await p.chromium.launch(executable_path=os.environ.get('H3_CHROME'),args=['--no-sandbox','--disable-dev-shm-usage','--disable-gpu','--allow-file-access-from-files'])
  sem=asyncio.Semaphore(3)
  async def paint(x):
   async with sem:
    page=await browser.new_page()
    try:
     await page.goto(x.as_uri(),wait_until='load')
     await page.evaluate('document.fonts.ready')
     mark=await page.locator('h1[id],h2[id]').evaluate_all("(els) => els.map(e=>[e.id,e.textContent.trim()])")
     # No network is needed. The absolute internal pseudo URLs become PDF destinations upon merge.
     dest=x.with_suffix('.pdf')
     await page.pdf(path=str(dest),print_background=True,prefer_css_page_size=True,outline=True,tagged=True)
     with pymupdf.open(dest) as doc: toc=doc.get_toc()
     x.with_suffix('.headings').write_text(json.dumps({'marks':mark,'toc':toc},ensure_ascii=False))
    finally:
     await page.close()
  await asyncio.gather(*(paint(x) for x in paths))
  await browser.close()
asyncio.run(run())
print('rendered',len(paths),'packets')
