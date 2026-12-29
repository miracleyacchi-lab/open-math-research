// Fixed exact scalar moment coefficient motifs; no tangent-rank matrices or shape search.
import assert from "node:assert/strict";
const motifs=[
  {
    "dims": [
      2,
      3
    ],
    "tau": 1,
    "groups": [
      [
        [
          0,
          1,
          3,
          4
        ]
      ]
    ],
    "pivots": [
      [
        0,
        1,
        3,
        4
      ]
    ],
    "det": [
      "115020"
    ]
  },
  {
    "dims": [
      2,
      2,
      2
    ],
    "tau": 1,
    "groups": [
      [
        [
          0,
          1,
          2,
          3
        ]
      ],
      [
        [
          4,
          5,
          6,
          7
        ]
      ]
    ],
    "pivots": [
      [
        0,
        1,
        2,
        3
      ],
      [
        4,
        5,
        6,
        7
      ]
    ],
    "det": [
      "-15552",
      "-1836000"
    ]
  },
  {
    "dims": [
      2,
      4
    ],
    "tau": 3,
    "groups": [
      [
        [
          0,
          1,
          2,
          3
        ]
      ],
      [
        [
          4,
          5,
          6,
          7
        ]
      ]
    ],
    "pivots": [
      [
        0,
        1,
        2,
        3
      ],
      [
        4,
        5,
        6,
        7
      ]
    ],
    "det": [
      "2904",
      "768984"
    ]
  },
  {
    "dims": [
      3,
      3
    ],
    "tau": 3,
    "groups": [
      [
        [
          0,
          1,
          2,
          3,
          4,
          5
        ],
        [
          3,
          4,
          5,
          6,
          7,
          8
        ]
      ]
    ],
    "pivots": [
      [
        0,
        1,
        2,
        3,
        5,
        6,
        7,
        8
      ]
    ],
    "det": [
      "199739619792"
    ]
  },
  {
    "dims": [
      2,
      2,
      3
    ],
    "tau": 3,
    "groups": [
      [
        [
          0,
          3,
          6,
          9
        ]
      ],
      [
        [
          1,
          4,
          7,
          10
        ]
      ],
      [
        [
          2,
          5,
          8,
          11
        ]
      ]
    ],
    "pivots": [
      [
        0,
        3,
        6,
        9
      ],
      [
        1,
        4,
        7,
        10
      ],
      [
        2,
        5,
        8,
        11
      ]
    ],
    "det": [
      "-184670280",
      "-359822736",
      "-590559984"
    ]
  },
  {
    "dims": [
      2,
      2,
      2,
      2
    ],
    "tau": 3,
    "groups": [
      [
        [
          0,
          4,
          8,
          12
        ]
      ],
      [
        [
          1,
          5,
          9,
          13
        ]
      ],
      [
        [
          2,
          6,
          10,
          14
        ]
      ],
      [
        [
          3,
          7,
          11,
          15
        ]
      ]
    ],
    "pivots": [
      [
        0,
        4,
        8,
        12
      ],
      [
        1,
        5,
        9,
        13
      ],
      [
        2,
        6,
        10,
        14
      ],
      [
        3,
        7,
        11,
        15
      ]
    ],
    "det": [
      "-2970157056",
      "-5508366336",
      "-9100394496",
      "-13958578176"
    ]
  }
];
function det(M){
 const A=M.map(x=>x.map(BigInt));let den=1n,sign=1n;
 for(let k=0;k<A.length-1;k++){
  const i=A.findIndex((r,j)=>j>=k&&r[k]!==0n);if(i<0)return 0n;
  if(i!==k){[A[i],A[k]]=[A[k],A[i]];sign=-sign;}
  const p=A[k][k];
  for(let i=k+1;i<A.length;i++){for(let j=k+1;j<A.length;j++){
   const num=A[i][j]*p-A[i][k]*A[k][j];assert.equal(num%den,0n);A[i][j]=num/den;
  }A[i][k]=0n;}den=p;
 }
 return sign*A.at(-1).at(-1);
}
for(const {dims,tau,groups,pivots,det:expected} of motifs){
 const stride=dims.map((_,i)=>dims.slice(i+1).reduce((a,b)=>a*b,1));
 const H=i=>{const out=[i];for(let k=0;k<dims.length;k++){const x=Math.floor(i/stride[k])%dims[k];for(let j=0;j<dims[k];j++)if(j!==x)out.push(i+(j-x)*stride[k]);}return out;};
 const gamma=i=>{const hs=H(i),t=i,e1=hs.reduce((s,x)=>s+x,0);let e2=0,e3=0;
  for(let j=0;j<hs.length;j++)for(let k=j+1;k<hs.length;k++){
   e2+=hs[j]*hs[k];for(let l=k+1;l<hs.length;l++)e3+=hs[j]*hs[k]*hs[l];
  }
  return tau===1?e3-e1*e2-e2*t-t**3:e3-t**3;
 };
 const got=pivots.map((g,i)=>det(g.map(j=>groups[i].flatMap(S=>S.includes(j)?[1,j**3,gamma(j),j*gamma(j)]:[0,0,0,0]))).toString());
 assert.deepEqual(got,expected);console.log(dims.join("x")+" tau="+tau+" "+got.join(","));
}
