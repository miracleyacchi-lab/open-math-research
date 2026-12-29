# Near-Full Balance second rounding correction

In immutable NearFullBalance-AllSlopes §5 lower endpoint mutual gain, replace the conservative factor .9978 by .9977. Indeed k_min/(L/c)≥1−1/1000−1/(1000c), minimum c=9; square (1−10/9000)^2=.997779012...>.9977. Then (7/9)*.375*.9977*1000=290.995833...>290, exactly the required margin. This is a minor safe rounding correction from independent auditor; no theorem/assumption change.
