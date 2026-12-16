import BoxCore65
/-! Exact interval routing for slim-cover64/boxes.tsv.
Input SHA256: b0fadde7d6c9a3597f1df0e0b1d41a82acf825ae9017775f800b2b163b1b37ad.
The 741 distinct tags are used at 774 leaves to keep the trees binary.
Each containment is checked by definitional equality. No computed geometric claim.
-/
namespace RectangularH3.FortyEight.Route65

def layer1 : Tree :=
  (.aspect 40
   (.axis 56
    (.aspect 36
     (.aspect 34
      (.axis 54
       (.aspect 33
        (.axis 51
         (.ratio 125
          (.leaf .submersion ⟨48,51,32,33,80,125⟩)
          (.ratio 135
           (.axis 48
            (.ratio 130
             (.leaf .submersion ⟨48,48,32,33,125,130⟩)
             (.leaf .submersion ⟨48,48,32,33,130,135⟩))
            (.leaf .submersion ⟨49,51,32,33,125,135⟩))
           (.leaf .submersion ⟨48,51,32,33,135,160⟩)))
         (.axis 53
          (.ratio 130
           (.leaf .submersion ⟨52,53,32,33,80,130⟩)
           (.leaf .submersion ⟨52,53,32,33,130,160⟩))
          (.ratio 128
           (.leaf .submersion ⟨54,54,32,33,80,128⟩)
           (.leaf .submersion ⟨54,54,32,33,128,160⟩))))
        (.axis 50
         (.ratio 135
          (.axis 48
           (.ratio 125
            (.leaf .submersion ⟨48,48,33,34,80,125⟩)
            (.leaf .submersion ⟨48,48,33,34,125,135⟩))
           (.leaf .submersion ⟨49,50,33,34,80,135⟩))
          (.leaf .submersion ⟨48,50,33,34,135,160⟩))
         (.axis 52
          (.ratio 140
           (.leaf .submersion ⟨51,52,33,34,80,140⟩)
           (.leaf .submersion ⟨51,52,33,35,140,160⟩))
          (.ratio 128
           (.leaf .submersion ⟨53,54,33,34,80,128⟩)
           (.leaf .submersion ⟨53,54,33,34,128,160⟩)))))
       (.ratio 128
        (.leaf .submersion ⟨55,56,32,34,80,128⟩)
        (.leaf .submersion ⟨55,56,32,34,128,160⟩)))
      (.axis 50
       (.ratio 140
        (.leaf .submersion ⟨48,50,34,36,80,140⟩)
        (.leaf .submersion ⟨48,50,34,36,140,160⟩))
       (.axis 52
        (.aspect 35
         (.ratio 140
          (.leaf .submersion ⟨51,52,34,35,80,140⟩)
          (.leaf .submersion ⟨51,52,33,35,140,160⟩))
         (.axis 51
          (.ratio 140
           (.leaf .submersion ⟨51,51,35,36,80,140⟩)
           (.leaf .submersion ⟨51,51,35,36,140,160⟩))
          (.leaf .submersion ⟨52,52,35,36,80,160⟩)))
        (.ratio 128
         (.leaf .submersion ⟨53,56,34,36,80,128⟩)
         (.leaf .submersion ⟨53,56,34,36,128,160⟩)))))
     (.axis 52
      (.aspect 38
       (.axis 49
        (.aspect 37
         (.axis 48
          (.ratio 140
           (.leaf .submersion ⟨48,48,36,37,80,140⟩)
           (.leaf .submersion ⟨48,48,36,37,140,160⟩))
          (.leaf .submersion ⟨49,49,36,37,80,160⟩))
         (.leaf .submersion ⟨48,49,37,38,80,160⟩))
        (.leaf .submersion ⟨50,52,36,38,80,160⟩))
       (.leaf .submersion ⟨48,52,38,40,80,160⟩))
      (.leaf .submersion ⟨53,56,36,40,80,160⟩)))
    (.ratio 128
     (.leaf .submersion ⟨57,64,32,40,80,128⟩)
     (.leaf .submersion ⟨57,64,32,40,128,160⟩)))
   (.aspect 64
    (.leaf .submersion ⟨48,64,40,64,80,160⟩)
    (.leaf .empty ⟨48,64,64,12800,80,160⟩)))

theorem layer1_ok : layer1.check (root 1) = true := by decide +kernel

def layer2 : Tree :=
  (.aspect 40
   (.axis 56
    (.aspect 36
     (.leaf .submersion ⟨48,56,32,36,160,240⟩)
     (.leaf .submersion ⟨48,56,36,40,160,240⟩))
    (.leaf .submersion ⟨57,64,32,40,160,240⟩))
   (.aspect 96
    (.aspect 64
     (.leaf .submersion ⟨48,64,40,64,160,240⟩)
     (.leaf .submersion ⟨48,64,64,96,160,240⟩))
    (.aspect 128
     (.leaf .submersion ⟨48,64,96,128,160,240⟩)
     (.leaf .submersion ⟨48,64,128,12800,160,240⟩))))

theorem layer2_ok : layer2.check (root 2) = true := by decide +kernel

def layer3 : Tree :=
  (.aspect 192
   (.aspect 64
    (.leaf .submersion ⟨48,64,32,64,240,320⟩)
    (.aspect 128
     (.leaf .submersion ⟨48,64,64,128,240,320⟩)
     (.leaf .submersion ⟨48,64,128,192,240,320⟩)))
   (.aspect 640
    (.axis 56
     (.aspect 240
      (.aspect 224
       (.axis 50
        (.aspect 208
         (.aspect 200
          (.leaf .submersion ⟨48,50,192,200,240,320⟩)
          (.axis 48
           (.ratio 280
            (.leaf .submersion ⟨48,48,200,208,240,280⟩)
            (.leaf .submersion ⟨48,48,200,208,280,320⟩))
           (.leaf .submersion ⟨49,50,200,208,240,320⟩)))
         (.aspect 216
          (.axis 49
           (.ratio 280
            (.leaf .submersion ⟨48,49,208,216,240,280⟩)
            (.leaf .submersion ⟨48,49,208,216,280,320⟩))
           (.leaf .submersion ⟨50,50,208,216,240,320⟩))
          (.ratio 280
           (.leaf .submersion ⟨48,50,216,224,240,280⟩)
           (.leaf .submersion ⟨48,50,216,224,280,320⟩))))
        (.leaf .submersion ⟨51,56,192,224,240,320⟩))
       (.axis 52
        (.aspect 232
         (.axis 51
          (.ratio 280
           (.leaf .submersion ⟨48,51,224,232,240,280⟩)
           (.leaf .submersion ⟨48,51,224,232,280,320⟩))
          (.leaf .submersion ⟨52,52,224,232,240,320⟩))
         (.ratio 280
          (.leaf .submersion ⟨48,52,232,240,240,280⟩)
          (.leaf .submersion ⟨48,52,232,240,280,320⟩)))
        (.leaf .submersion ⟨53,56,224,240,240,320⟩)))
      (.aspect 544
       (.axis 50
        (.aspect 272
         (.ratio 280
          (.leaf .submersion ⟨48,53,240,272,240,280⟩)
          (.leaf .submersion ⟨48,53,240,272,280,320⟩))
         (.ratio 280
          (.leaf .submersion ⟨48,50,272,544,240,280⟩)
          (.aspect 400
           (.axis 49
            (.aspect 312
             (.aspect 288
              (.aspect 280
               (.leaf .submersion ⟨48,49,272,280,280,320⟩)
               (.leaf .submersion ⟨48,49,280,288,280,320⟩))
              (.aspect 296
               (.leaf .submersion ⟨48,49,288,296,280,320⟩)
               (.leaf .submersion ⟨48,49,296,312,280,320⟩)))
             (.aspect 344
              (.aspect 328
               (.leaf .submersion ⟨48,49,312,328,280,320⟩)
               (.leaf .submersion ⟨48,49,328,344,280,320⟩))
              (.aspect 376
               (.leaf .submersion ⟨48,49,344,376,280,320⟩)
               (.leaf .submersion ⟨48,49,376,400,280,320⟩))))
            (.aspect 304
             (.leaf .submersion ⟨50,50,272,304,280,320⟩)
             (.aspect 352
              (.leaf .submersion ⟨50,50,304,352,280,320⟩)
              (.leaf .submersion ⟨50,50,352,400,280,320⟩))))
           (.aspect 464
            (.leaf .submersion ⟨48,50,400,464,280,320⟩)
            (.leaf .submersion ⟨48,50,464,544,280,320⟩)))))
        (.aspect 320
         (.aspect 296
          (.axis 53
           (.aspect 272
            (.ratio 280
             (.leaf .submersion ⟨48,53,240,272,240,280⟩)
             (.leaf .submersion ⟨48,53,240,272,280,320⟩))
            (.ratio 280
             (.leaf .submersion ⟨51,53,272,296,240,280⟩)
             (.leaf .submersion ⟨51,53,272,296,280,320⟩)))
           (.aspect 256
            (.leaf .submersion ⟨54,56,240,256,240,320⟩)
            (.axis 54
             (.aspect 280
              (.leaf .submersion ⟨54,54,256,280,240,320⟩)
              (.leaf .submersion ⟨54,54,280,296,240,320⟩))
             (.aspect 288
              (.leaf .submersion ⟨55,56,256,288,240,320⟩)
              (.leaf .submersion ⟨55,56,288,304,240,320⟩)))))
          (.axis 51
           (.aspect 312
            (.ratio 280
             (.leaf .submersion ⟨51,51,296,312,240,280⟩)
             (.leaf .submersion ⟨51,51,296,312,280,320⟩))
            (.leaf .submersion ⟨51,52,312,320,240,320⟩))
           (.aspect 304
            (.axis 54
             (.leaf .submersion ⟨52,54,296,304,240,320⟩)
             (.leaf .submersion ⟨55,56,288,304,240,320⟩))
            (.axis 52
             (.aspect 312
              (.leaf .submersion ⟨52,52,304,312,240,320⟩)
              (.leaf .submersion ⟨51,52,312,320,240,320⟩))
             (.leaf .submersion ⟨53,56,304,320,240,320⟩)))))
         (.aspect 352
          (.axis 52
           (.aspect 336
            (.leaf .submersion ⟨51,52,320,336,240,320⟩)
            (.leaf .submersion ⟨51,52,336,352,240,320⟩))
           (.leaf .submersion ⟨53,56,320,352,240,320⟩))
          (.aspect 448
           (.aspect 384
            (.leaf .submersion ⟨51,56,352,384,240,320⟩)
            (.leaf .submersion ⟨51,56,384,448,240,320⟩))
           (.axis 52
            (.leaf .submersion ⟨51,52,448,544,240,320⟩)
            (.leaf .submersion ⟨53,56,448,640,240,320⟩))))))
       (.axis 52
        (.aspect 576
         (.axis 49
          (.aspect 560
           (.ratio 280
            (.leaf .submersion ⟨48,49,544,560,240,280⟩)
            (.leaf .submersion ⟨48,49,544,560,280,320⟩))
           (.axis 48
            (.ratio 280
             (.leaf .submersion ⟨48,48,560,576,240,280⟩)
             (.leaf .submersion ⟨48,48,560,576,280,320⟩))
            (.leaf .mixed ⟨49,49,560,576,240,320⟩)))
          (.axis 50
           (.ratio 280
            (.leaf .submersion ⟨50,50,544,576,240,280⟩)
            (.leaf .submersion ⟨50,50,544,576,280,320⟩))
           (.leaf .submersion ⟨51,52,544,576,240,320⟩)))
         (.aspect 608
          (.axis 49
           (.aspect 592
            (.leaf .mixed ⟨48,49,576,592,240,320⟩)
            (.leaf .submersion ⟨48,49,592,608,240,320⟩))
           (.leaf .submersion ⟨50,52,576,608,240,320⟩))
          (.leaf .submersion ⟨48,52,608,640,240,320⟩)))
        (.leaf .submersion ⟨53,56,448,640,240,320⟩))))
     (.aspect 320
      (.aspect 256
       (.leaf .submersion ⟨57,64,192,256,240,320⟩)
       (.leaf .submersion ⟨57,64,256,320,240,320⟩))
      (.aspect 512
       (.leaf .submersion ⟨57,64,320,512,240,320⟩)
       (.leaf .submersion ⟨57,64,512,640,240,320⟩))))
    (.aspect 768
     (.leaf .submersion ⟨48,64,640,768,240,320⟩)
     (.aspect 1024
      (.leaf .submersion ⟨48,64,768,1024,240,320⟩)
      (.leaf .submersion ⟨48,64,1024,12800,240,320⟩)))))

theorem layer3_ok : layer3.check (root 3) = true := by decide +kernel

def layer4 : Tree :=
  (.aspect 192
   (.aspect 64
    (.aspect 40
     (.leaf .submersion ⟨48,64,32,40,320,400⟩)
     (.leaf .submersion ⟨48,64,40,64,320,400⟩))
    (.aspect 128
     (.leaf .submersion ⟨48,64,64,128,320,400⟩)
     (.leaf .submersion ⟨48,64,128,192,320,400⟩)))
   (.aspect 512
    (.aspect 256
     (.leaf .submersion ⟨48,64,192,256,320,400⟩)
     (.leaf .submersion ⟨48,64,256,512,320,400⟩))
    (.aspect 2016
     (.leaf .submersion ⟨48,64,512,2048,320,400⟩)
     (.leaf .submersion ⟨48,64,2016,12800,320,400⟩))))

theorem layer4_ok : layer4.check (root 4) = true := by decide +kernel

def layer5 : Tree :=
  (.aspect 40
   (.axis 52
    (.aspect 34
     (.axis 50
      (.aspect 33
       (.axis 49
        (.ratio 440
         (.leaf .submersion ⟨48,49,32,33,400,440⟩)
         (.leaf .submersion ⟨48,49,32,33,440,480⟩))
        (.leaf .submersion ⟨50,50,32,33,400,480⟩))
       (.axis 48
        (.ratio 440
         (.leaf .submersion ⟨48,48,33,34,400,440⟩)
         (.leaf .submersion ⟨48,48,33,34,440,480⟩))
        (.leaf .submersion ⟨49,50,33,34,400,480⟩)))
      (.leaf .submersion ⟨51,52,32,34,400,480⟩))
     (.aspect 36
      (.axis 49
       (.aspect 35
        (.leaf .submersion ⟨48,49,34,35,400,480⟩)
        (.axis 48
         (.ratio 440
          (.leaf .submersion ⟨48,48,35,36,400,440⟩)
          (.leaf .submersion ⟨48,48,35,36,440,480⟩))
         (.leaf .submersion ⟨49,49,35,36,400,480⟩)))
       (.leaf .submersion ⟨50,52,34,36,400,480⟩))
      (.aspect 38
       (.leaf .submersion ⟨48,52,36,38,400,480⟩)
       (.leaf .submersion ⟨48,52,38,40,400,480⟩))))
    (.axis 56
     (.leaf .submersion ⟨53,56,32,40,400,480⟩)
     (.leaf .submersion ⟨57,64,32,40,400,480⟩)))
   (.aspect 192
    (.aspect 64
     (.aspect 48
      (.leaf .submersion ⟨48,64,40,48,400,480⟩)
      (.leaf .submersion ⟨48,64,48,64,400,480⟩))
     (.aspect 128
      (.leaf .submersion ⟨48,64,64,128,400,480⟩)
      (.leaf .submersion ⟨48,64,128,192,400,480⟩)))
    (.aspect 384
     (.aspect 256
      (.leaf .submersion ⟨48,64,192,256,400,480⟩)
      (.leaf .submersion ⟨48,64,256,384,400,480⟩))
     (.aspect 1024
      (.leaf .submersion ⟨48,64,384,1024,400,480⟩)
      (.leaf .submersion ⟨48,64,1024,12800,400,480⟩)))))

theorem layer5_ok : layer5.check (root 5) = true := by decide +kernel

def layer6 : Tree :=
  (.aspect 64
   (.aspect 40
    (.axis 56
     (.aspect 36
      (.leaf .wide ⟨48,56,32,36,480,560⟩)
      (.axis 52
       (.leaf .wide ⟨48,52,36,40,480,560⟩)
       (.aspect 38
        (.axis 54
         (.leaf .wide ⟨53,54,36,38,480,560⟩)
         (.leaf .submersion ⟨55,56,36,38,480,560⟩))
        (.leaf .submersion ⟨53,56,38,40,480,560⟩))))
     (.leaf .submersion ⟨57,64,32,40,480,560⟩))
    (.axis 56
     (.aspect 48
      (.axis 50
       (.aspect 46
        (.leaf .wide ⟨48,50,40,46,480,560⟩)
        (.leaf .submersion ⟨48,50,46,48,480,560⟩))
       (.aspect 44
        (.axis 52
         (.leaf .submersion ⟨51,52,40,44,480,560⟩)
         (.leaf .submersion ⟨53,56,40,44,480,560⟩))
        (.leaf .submersion ⟨51,56,44,48,480,560⟩)))
      (.aspect 56
       (.leaf .submersion ⟨48,56,48,56,480,560⟩)
       (.leaf .submersion ⟨48,56,56,64,480,560⟩)))
     (.leaf .submersion ⟨57,64,40,64,480,560⟩)))
   (.aspect 192
    (.aspect 80
     (.leaf .submersion ⟨48,64,64,80,480,560⟩)
     (.aspect 128
      (.leaf .submersion ⟨48,64,80,128,480,560⟩)
      (.leaf .submersion ⟨48,64,128,192,480,560⟩)))
    (.aspect 256
     (.axis 56
      (.aspect 224
       (.leaf .submersion ⟨48,56,192,224,480,560⟩)
       (.leaf .submersion ⟨48,56,224,256,480,560⟩))
      (.leaf .submersion ⟨57,64,192,256,480,560⟩))
     (.aspect 1024
      (.leaf .submersion ⟨48,64,256,1024,480,560⟩)
      (.leaf .submersion ⟨48,64,1024,12800,480,560⟩)))))

theorem layer6_ok : layer6.check (root 6) = true := by decide +kernel

def layer7 : Tree :=
  (.aspect 192
   (.aspect 64
    (.aspect 48
     (.leaf .wide ⟨48,64,32,48,560,640⟩)
     (.axis 56
      (.aspect 56
       (.leaf .wide ⟨48,56,48,56,560,640⟩)
       (.axis 52
        (.leaf .wide ⟨48,52,56,64,560,640⟩)
        (.leaf .submersion ⟨53,56,56,64,560,640⟩)))
      (.leaf .submersion ⟨57,64,48,64,560,640⟩)))
    (.aspect 80
     (.axis 56
      (.aspect 72
       (.leaf .submersion ⟨48,56,64,72,560,640⟩)
       (.leaf .submersion ⟨48,56,72,80,560,640⟩))
      (.leaf .submersion ⟨57,64,64,80,560,640⟩))
     (.aspect 96
      (.leaf .submersion ⟨48,64,80,96,560,640⟩)
      (.aspect 128
       (.leaf .submersion ⟨48,64,96,128,560,640⟩)
       (.leaf .submersion ⟨48,64,128,192,560,640⟩)))))
   (.aspect 384
    (.aspect 320
     (.axis 56
      (.aspect 256
       (.aspect 224
        (.leaf .submersion ⟨48,56,192,224,560,640⟩)
        (.leaf .submersion ⟨48,56,224,256,560,640⟩))
       (.aspect 288
        (.leaf .submersion ⟨48,56,256,288,560,640⟩)
        (.leaf .submersion ⟨48,56,288,320,560,640⟩)))
      (.leaf .submersion ⟨57,64,192,320,560,640⟩))
     (.leaf .submersion ⟨48,64,320,384,560,640⟩))
    (.aspect 512
     (.axis 56
      (.aspect 448
       (.leaf .submersion ⟨48,56,384,448,560,640⟩)
       (.leaf .submersion ⟨48,56,448,512,560,640⟩))
      (.leaf .submersion ⟨57,64,384,512,560,640⟩))
     (.aspect 768
      (.leaf .submersion ⟨48,64,512,768,560,640⟩)
      (.aspect 2016
       (.leaf .submersion ⟨48,64,768,2048,560,640⟩)
       (.leaf .submersion ⟨48,64,2016,12800,560,640⟩))))))

theorem layer7_ok : layer7.check (root 7) = true := by decide +kernel

def layer8 : Tree :=
  (.aspect 192
   (.aspect 96
    (.aspect 64
     (.leaf .wide ⟨48,64,32,64,640,720⟩)
     (.axis 56
      (.aspect 88
       (.leaf .wide ⟨48,56,64,88,640,720⟩)
       (.leaf .submersion ⟨48,56,88,96,640,720⟩))
      (.leaf .submersion ⟨57,64,64,96,640,720⟩)))
    (.axis 56
     (.aspect 144
      (.axis 52
       (.aspect 120
        (.aspect 104
         (.leaf .submersion ⟨48,52,96,104,640,720⟩)
         (.leaf .submersion ⟨48,52,104,120,640,720⟩))
        (.aspect 128
         (.axis 50
          (.aspect 124
           (.leaf .submersion ⟨48,50,120,124,640,720⟩)
           (.leaf .submersion ⟨48,50,124,128,640,720⟩))
          (.leaf .submersion ⟨51,52,120,128,640,720⟩))
         (.aspect 136
          (.leaf .submersion ⟨48,52,128,136,640,720⟩)
          (.leaf .submersion ⟨48,52,136,144,640,720⟩))))
       (.leaf .submersion ⟨53,56,96,144,640,720⟩))
      (.aspect 176
       (.axis 52
        (.aspect 152
         (.leaf .submersion ⟨48,52,144,152,640,720⟩)
         (.aspect 160
          (.leaf .submersion ⟨48,52,152,160,640,720⟩)
          (.leaf .submersion ⟨48,52,160,176,640,720⟩)))
        (.leaf .submersion ⟨53,56,144,176,640,720⟩))
       (.leaf .submersion ⟨48,56,176,192,640,720⟩)))
     (.leaf .submersion ⟨57,64,96,192,640,720⟩)))
   (.aspect 320
    (.axis 56
     (.aspect 256
      (.axis 52
       (.aspect 224
        (.aspect 208
         (.leaf .submersion ⟨48,52,192,208,640,720⟩)
         (.axis 50
          (.leaf .submersion ⟨48,50,208,224,640,720⟩)
          (.leaf .submersion ⟨51,52,208,224,640,720⟩)))
        (.aspect 240
         (.leaf .submersion ⟨48,52,224,240,640,720⟩)
         (.leaf .submersion ⟨48,52,240,256,640,720⟩)))
       (.leaf .submersion ⟨53,56,192,256,640,720⟩))
      (.leaf .submersion ⟨48,56,256,320,640,720⟩))
     (.leaf .submersion ⟨57,64,192,320,640,720⟩))
    (.aspect 512
     (.leaf .submersion ⟨48,64,320,512,640,720⟩)
     (.aspect 2016
      (.leaf .submersion ⟨48,64,512,2048,640,720⟩)
      (.leaf .submersion ⟨48,64,2016,12800,640,720⟩)))))

theorem layer8_ok : layer8.check (root 8) = true := by decide +kernel

def layer9 : Tree :=
  (.aspect 160
   (.aspect 96
    (.leaf .wide ⟨48,64,32,96,720,800⟩)
    (.axis 56
     (.aspect 136
      (.aspect 128
       (.aspect 112
        (.leaf .wide ⟨48,56,96,112,720,800⟩)
        (.axis 52
         (.leaf .wide ⟨48,52,112,128,720,800⟩)
         (.aspect 120
          (.leaf .wide ⟨53,56,112,120,720,800⟩)
          (.axis 54
           (.leaf .wide ⟨53,54,120,128,720,800⟩)
           (.leaf .submersion ⟨55,56,120,128,720,800⟩)))))
       (.axis 50
        (.leaf .wide ⟨48,50,128,136,720,800⟩)
        (.axis 54
         (.aspect 132
          (.axis 53
           (.leaf .wide ⟨51,53,128,132,720,800⟩)
           (.ratio 760
            (.leaf .wide ⟨54,54,128,132,720,760⟩)
            (.leaf .submersion ⟨54,54,128,132,760,800⟩)))
          (.axis 52
           (.axis 51
            (.leaf .wide ⟨51,51,132,136,720,800⟩)
            (.ratio 770
             (.leaf .wide ⟨52,52,132,136,720,770⟩)
             (.leaf .submersion ⟨52,52,132,136,770,800⟩)))
           (.ratio 760
            (.leaf .wide ⟨53,54,132,136,720,760⟩)
            (.leaf .submersion ⟨53,54,132,136,760,800⟩))))
         (.leaf .submersion ⟨55,56,128,136,720,800⟩))))
      (.axis 49
       (.aspect 148
        (.aspect 144
         (.leaf .wide ⟨48,49,136,144,720,800⟩)
         (.leaf .submersion ⟨48,49,144,148,720,800⟩))
        (.aspect 152
         (.leaf .submersion ⟨48,49,148,152,720,800⟩)
         (.aspect 156
          (.leaf .submersion ⟨48,49,152,156,720,800⟩)
          (.leaf .submersion ⟨48,49,156,160,720,800⟩))))
       (.aspect 144
        (.leaf .submersion ⟨50,56,136,144,720,800⟩)
        (.leaf .submersion ⟨50,56,144,160,720,800⟩))))
     (.leaf .submersion ⟨57,64,96,160,720,800⟩)))
   (.aspect 640
    (.axis 56
     (.aspect 320
      (.aspect 192
       (.axis 49
        (.aspect 176
         (.aspect 168
          (.aspect 164
           (.leaf .submersion ⟨48,49,160,164,720,800⟩)
           (.leaf .submersion ⟨48,49,164,168,720,800⟩))
          (.aspect 172
           (.leaf .submersion ⟨48,49,168,172,720,800⟩)
           (.leaf .submersion ⟨48,49,172,176,720,800⟩)))
         (.aspect 184
          (.aspect 180
           (.leaf .submersion ⟨48,49,176,180,720,800⟩)
           (.leaf .submersion ⟨48,49,180,184,720,800⟩))
          (.aspect 188
           (.leaf .submersion ⟨48,49,184,188,720,800⟩)
           (.leaf .submersion ⟨48,49,188,192,720,800⟩))))
        (.leaf .submersion ⟨50,56,160,192,720,800⟩))
       (.axis 52
        (.aspect 272
         (.aspect 240
          (.axis 50
           (.aspect 200
            (.axis 49
             (.aspect 196
              (.leaf .submersion ⟨48,49,192,196,720,800⟩)
              (.leaf .submersion ⟨48,49,196,200,720,800⟩))
             (.leaf .submersion ⟨50,50,192,200,720,800⟩))
            (.axis 48
             (.aspect 232
              (.ratio 760
               (.leaf .wide ⟨48,48,200,232,720,760⟩)
               (.leaf .submersion ⟨48,48,200,232,760,800⟩))
              (.leaf .mixed ⟨48,48,232,240,720,800⟩))
             (.aspect 216
              (.leaf .submersion ⟨49,50,200,216,720,800⟩)
              (.leaf .submersion ⟨49,50,216,240,720,800⟩))))
           (.leaf .submersion ⟨51,52,192,240,720,800⟩))
          (.axis 50
           (.aspect 256
            (.axis 49
             (.aspect 248
              (.leaf .mixed ⟨48,49,240,248,720,800⟩)
              (.leaf .mixed ⟨48,49,248,256,720,800⟩))
             (.leaf .submersion ⟨50,50,240,256,720,800⟩))
            (.aspect 264
             (.leaf .mixed ⟨48,50,256,264,720,800⟩)
             (.leaf .mixed ⟨48,50,264,272,720,800⟩)))
           (.leaf .submersion ⟨51,52,240,272,720,800⟩)))
         (.axis 49
          (.aspect 296
           (.aspect 280
            (.leaf .mixed ⟨48,49,272,280,720,800⟩)
            (.axis 48
             (.ratio 760
              (.leaf .wide ⟨48,48,280,296,720,760⟩)
              (.leaf .submersion ⟨48,48,280,296,760,800⟩))
             (.aspect 288
              (.leaf .mixed ⟨49,49,280,288,720,800⟩)
              (.leaf .mixed ⟨49,49,288,296,720,800⟩))))
           (.aspect 304
            (.leaf .mixed ⟨48,49,296,304,720,800⟩)
            (.aspect 312
             (.leaf .mixed ⟨48,49,304,312,720,800⟩)
             (.leaf .mixed ⟨48,49,312,320,720,800⟩))))
          (.aspect 288
           (.leaf .mixed ⟨50,52,272,288,720,800⟩)
           (.aspect 304
            (.leaf .mixed ⟨50,52,288,304,720,800⟩)
            (.leaf .mixed ⟨50,52,304,320,720,800⟩)))))
        (.aspect 256
         (.leaf .submersion ⟨53,56,192,256,720,800⟩)
         (.leaf .submersion ⟨53,56,256,320,720,800⟩))))
      (.aspect 384
       (.aspect 352
        (.axis 50
         (.aspect 336
          (.leaf .mixed ⟨48,50,320,336,720,800⟩)
          (.leaf .mixed ⟨48,50,336,352,720,800⟩))
         (.leaf .mixed ⟨51,56,320,352,720,800⟩))
        (.leaf .mixed ⟨48,56,352,384,720,800⟩))
       (.aspect 448
        (.axis 52
         (.aspect 416
          (.leaf .mixed ⟨48,52,384,416,720,800⟩)
          (.leaf .mixed ⟨48,52,416,448,720,800⟩))
         (.leaf .submersion ⟨53,56,384,448,720,800⟩))
        (.aspect 512
         (.leaf .mixed ⟨48,56,448,512,720,800⟩)
         (.aspect 576
          (.leaf .mixed ⟨48,56,512,576,720,800⟩)
          (.leaf .mixed ⟨48,56,576,640,720,800⟩))))))
     (.aspect 256
      (.leaf .submersion ⟨57,64,160,256,720,800⟩)
      (.leaf .submersion ⟨57,64,256,640,720,800⟩)))
    (.aspect 1024
     (.aspect 768
      (.leaf .mixed ⟨48,64,640,768,720,800⟩)
      (.leaf .mixed ⟨48,64,768,1024,720,800⟩))
     (.aspect 2016
      (.leaf .mixed ⟨48,64,1024,2048,720,800⟩)
      (.leaf .mixed ⟨48,64,2016,12800,720,800⟩)))))

theorem layer9_ok : layer9.check (root 9) = true := by decide +kernel

def layer10 : Tree :=
  (.aspect 384
   (.aspect 256
    (.leaf .wide ⟨48,64,32,256,800,880⟩)
    (.axis 56
     (.aspect 320
      (.leaf .wide ⟨48,56,256,320,800,880⟩)
      (.leaf .mixed ⟨48,56,320,384,800,880⟩))
     (.leaf .submersion ⟨57,64,256,384,800,880⟩)))
   (.aspect 512
    (.leaf .mixed ⟨48,64,384,512,800,880⟩)
    (.aspect 1024
     (.leaf .mixed ⟨48,64,512,1024,800,880⟩)
     (.leaf .mixed ⟨48,64,1024,12800,800,880⟩))))

theorem layer10_ok : layer10.check (root 10) = true := by decide +kernel

def layer11 : Tree :=
  (.aspect 1536
   (.aspect 320
    (.leaf .wide ⟨48,64,32,320,880,960⟩)
    (.axis 56
     (.aspect 496
      (.aspect 448
       (.aspect 384
        (.leaf .wide ⟨48,56,320,384,880,960⟩)
        (.axis 52
         (.leaf .wide ⟨48,52,384,448,880,960⟩)
         (.aspect 432
          (.leaf .wide ⟨53,56,384,432,880,960⟩)
          (.axis 54
           (.leaf .wide ⟨53,54,432,448,880,960⟩)
           (.leaf .mixed ⟨55,56,432,448,880,960⟩)))))
       (.axis 54
        (.axis 50
         (.leaf .wide ⟨48,50,448,496,880,960⟩)
         (.aspect 464
          (.axis 53
           (.leaf .wide ⟨51,53,448,464,880,960⟩)
           (.ratio 920
            (.leaf .wide ⟨54,54,448,464,880,920⟩)
            (.leaf .mixed ⟨54,54,448,464,920,960⟩)))
          (.aspect 480
           (.axis 51
            (.leaf .wide ⟨51,51,464,480,880,960⟩)
            (.ratio 920
             (.leaf .wide ⟨52,54,464,480,880,920⟩)
             (.leaf .mixed ⟨52,54,464,480,920,960⟩)))
           (.ratio 920
            (.leaf .wide ⟨51,54,480,496,880,920⟩)
            (.leaf .mixed ⟨51,54,480,496,920,960⟩)))))
        (.aspect 480
         (.leaf .mixed ⟨55,56,448,480,880,960⟩)
         (.leaf .mixed ⟨55,56,480,496,880,960⟩))))
      (.aspect 864
       (.aspect 528
        (.axis 48
         (.aspect 512
          (.leaf .wide ⟨48,48,496,512,880,960⟩)
          (.ratio 940
           (.leaf .wide ⟨48,48,512,576,880,940⟩)
           (.leaf .mixed ⟨48,48,512,528,940,960⟩)))
         (.axis 54
          (.ratio 920
           (.leaf .wide ⟨49,54,496,528,880,920⟩)
           (.leaf .mixed ⟨49,54,496,528,920,960⟩))
          (.aspect 512
           (.leaf .mixed ⟨55,56,496,512,880,960⟩)
           (.leaf .mixed ⟨55,56,512,528,880,960⟩))))
        (.axis 50
         (.aspect 768
          (.aspect 704
           (.ratio 920
            (.aspect 576
             (.axis 48
              (.leaf .wide ⟨48,48,512,576,880,940⟩)
              (.aspect 544
               (.leaf .wide ⟨49,55,528,544,880,920⟩)
               (.axis 49
                (.leaf .wide ⟨49,49,544,576,880,920⟩)
                (.leaf .wide ⟨50,50,544,704,880,920⟩))))
             (.axis 49
              (.aspect 672
               (.leaf .wide ⟨48,49,576,672,880,920⟩)
               (.axis 48
                (.leaf .wide ⟨48,48,672,704,880,920⟩)
                (.leaf .mixed ⟨49,49,672,720,880,960⟩)))
              (.leaf .wide ⟨50,50,544,704,880,920⟩)))
            (.aspect 640
             (.axis 48
              (.aspect 576
               (.ratio 940
                (.leaf .wide ⟨48,48,512,576,880,940⟩)
                (.leaf .mixed ⟨48,48,528,576,940,960⟩))
               (.aspect 592
                (.leaf .mixed ⟨48,48,576,592,920,960⟩)
                (.leaf .mixed ⟨48,48,592,640,920,960⟩)))
              (.aspect 544
               (.leaf .mixed ⟨49,55,528,544,920,960⟩)
               (.axis 49
                (.leaf .mixed ⟨49,49,544,640,920,960⟩)
                (.leaf .mixed ⟨50,50,544,704,920,960⟩))))
             (.axis 49
              (.aspect 672
               (.aspect 656
                (.leaf .mixed ⟨48,49,640,656,920,960⟩)
                (.leaf .mixed ⟨48,49,656,672,920,960⟩))
               (.axis 48
                (.leaf .mixed ⟨48,48,672,704,920,960⟩)
                (.leaf .mixed ⟨49,49,672,720,880,960⟩)))
              (.leaf .mixed ⟨50,50,544,704,920,960⟩))))
           (.axis 48
            (.leaf .mixed ⟨48,48,704,768,880,960⟩)
            (.axis 49
             (.aspect 720
              (.leaf .mixed ⟨49,49,672,720,880,960⟩)
              (.leaf .mixed ⟨49,49,720,768,880,960⟩))
             (.leaf .mixed ⟨50,50,704,768,880,960⟩))))
          (.axis 49
           (.aspect 832
            (.leaf .mixed ⟨48,49,768,832,880,960⟩)
            (.leaf .mixed ⟨48,49,832,864,880,960⟩))
           (.leaf .mixed ⟨50,50,768,864,880,960⟩)))
         (.aspect 720
          (.axis 55
           (.aspect 544
            (.ratio 920
             (.leaf .wide ⟨49,55,528,544,880,920⟩)
             (.leaf .mixed ⟨49,55,528,544,920,960⟩))
            (.ratio 920
             (.leaf .wide ⟨51,55,544,720,880,920⟩)
             (.leaf .mixed ⟨51,55,544,720,920,960⟩)))
           (.leaf .mixed ⟨56,56,528,816,880,960⟩))
          (.aspect 768
           (.axis 55
            (.axis 53
             (.aspect 736
              (.ratio 920
               (.leaf .wide ⟨51,53,720,736,880,920⟩)
               (.axis 52
                (.leaf .mixed ⟨51,52,720,736,920,960⟩)
                (.leaf .mixed ⟨53,53,720,736,920,960⟩)))
              (.axis 51
               (.leaf .mixed ⟨51,51,736,784,880,960⟩)
               (.aspect 752
                (.ratio 920
                 (.leaf .wide ⟨52,53,736,752,880,920⟩)
                 (.leaf .mixed ⟨52,53,736,752,920,960⟩))
                (.ratio 920
                 (.leaf .wide ⟨52,55,752,768,880,920⟩)
                 (.leaf .mixed ⟨52,53,752,768,920,960⟩)))))
             (.aspect 752
              (.ratio 930
               (.leaf .wide ⟨54,55,720,752,880,930⟩)
               (.leaf .mixed ⟨54,55,720,752,930,960⟩))
              (.ratio 920
               (.leaf .wide ⟨52,55,752,768,880,920⟩)
               (.axis 54
                (.leaf .mixed ⟨54,54,752,768,920,960⟩)
                (.leaf .mixed ⟨55,55,752,768,920,960⟩)))))
            (.leaf .mixed ⟨56,56,528,816,880,960⟩))
           (.axis 52
            (.aspect 784
             (.axis 51
              (.leaf .mixed ⟨51,51,736,784,880,960⟩)
              (.leaf .mixed ⟨52,52,768,784,880,960⟩))
             (.aspect 832
              (.leaf .mixed ⟨51,52,784,832,880,960⟩)
              (.leaf .mixed ⟨51,52,832,1088,880,960⟩)))
            (.axis 54
             (.aspect 800
              (.ratio 920
               (.leaf .wide ⟨53,55,768,800,880,920⟩)
               (.aspect 784
                (.leaf .mixed ⟨53,54,768,784,920,960⟩)
                (.leaf .mixed ⟨53,54,784,800,920,960⟩)))
              (.axis 53
               (.aspect 848
                (.leaf .mixed ⟨53,53,800,848,880,960⟩)
                (.leaf .mixed ⟨53,53,848,864,880,960⟩))
               (.aspect 848
                (.ratio 920
                 (.leaf .wide ⟨54,54,800,848,880,920⟩)
                 (.leaf .mixed ⟨54,54,800,848,920,960⟩))
                (.leaf .mixed ⟨54,54,848,864,880,960⟩))))
             (.aspect 816
              (.axis 55
               (.aspect 800
                (.ratio 920
                 (.leaf .wide ⟨53,55,768,800,880,920⟩)
                 (.leaf .mixed ⟨55,55,768,800,920,960⟩))
                (.leaf .mixed ⟨55,55,800,816,880,960⟩))
               (.leaf .mixed ⟨56,56,528,816,880,960⟩))
              (.aspect 832
               (.leaf .mixed ⟨55,56,816,832,880,960⟩)
               (.leaf .mixed ⟨55,56,832,864,880,960⟩)))))))))
       (.axis 52
        (.aspect 1088
         (.axis 50
          (.leaf .mixed ⟨48,50,864,1088,880,960⟩)
          (.leaf .mixed ⟨51,52,832,1088,880,960⟩))
         (.leaf .mixed ⟨48,52,1088,1536,880,960⟩))
        (.aspect 960
         (.axis 54
          (.aspect 896
           (.leaf .mixed ⟨53,54,864,896,880,960⟩)
           (.leaf .mixed ⟨53,54,896,960,880,960⟩))
          (.aspect 896
           (.leaf .mixed ⟨55,56,864,896,880,960⟩)
           (.leaf .mixed ⟨55,56,896,960,880,960⟩)))
         (.aspect 1024
          (.leaf .mixed ⟨53,56,960,1024,880,960⟩)
          (.aspect 1152
           (.leaf .mixed ⟨53,56,1024,1152,880,960⟩)
           (.leaf .mixed ⟨53,56,1152,1536,880,960⟩)))))))
     (.aspect 512
      (.leaf .mixed ⟨57,64,320,512,880,960⟩)
      (.leaf .mixed ⟨57,64,512,1536,880,960⟩))))
   (.axis 56
    (.aspect 1760
     (.leaf .mixed ⟨48,56,1536,2048,880,960⟩)
     (.leaf .mixed ⟨48,56,1760,12800,880,960⟩))
    (.leaf .mixed ⟨57,64,1536,12800,880,960⟩)))

theorem layer11_ok : layer11.check (root 11) = true := by decide +kernel

def layer12 : Tree :=
  (.aspect 384
   (.leaf .wide ⟨48,64,32,384,960,1040⟩)
   (.aspect 1536
    (.axis 56
     (.aspect 512
      (.leaf .wide ⟨48,56,384,512,960,1040⟩)
      (.aspect 896
       (.axis 52
        (.aspect 608
         (.aspect 576
          (.leaf .wide ⟨48,52,512,576,960,1040⟩)
          (.ratio 1000
           (.leaf .wide ⟨48,52,576,608,960,1000⟩)
           (.leaf .mixed ⟨48,52,576,608,1000,1040⟩)))
         (.aspect 704
          (.leaf .mixed ⟨48,52,608,704,960,1040⟩)
          (.leaf .mixed ⟨48,52,704,896,960,1040⟩)))
        (.aspect 640
         (.leaf .mixed ⟨53,56,512,640,960,1040⟩)
         (.leaf .mixed ⟨53,56,640,896,960,1040⟩)))
       (.leaf .mixed ⟨48,56,896,1536,960,1040⟩)))
     (.aspect 768
      (.leaf .mixed ⟨57,64,384,768,960,1040⟩)
      (.leaf .mixed ⟨57,64,768,1536,960,1040⟩)))
    (.leaf .mixed ⟨48,64,1536,12800,960,1040⟩)))

theorem layer12_ok : layer12.check (root 12) = true := by decide +kernel

def layer13 : Tree :=
  (.aspect 640
   (.aspect 576
    (.aspect 512
     (.leaf .wide ⟨48,64,32,512,1040,1120⟩)
     (.axis 56
      (.leaf .wide ⟨48,56,512,576,1040,1120⟩)
      (.leaf .mixed ⟨57,64,512,576,1040,1120⟩)))
    (.axis 52
     (.leaf .wide ⟨48,52,576,640,1040,1120⟩)
     (.axis 56
      (.aspect 608
       (.leaf .wide ⟨53,56,576,608,1040,1120⟩)
       (.leaf .mixed ⟨53,56,608,640,1040,1120⟩))
      (.leaf .mixed ⟨57,64,576,640,1040,1120⟩))))
   (.aspect 896
    (.axis 50
     (.aspect 768
      (.aspect 704
       (.leaf .wide ⟨48,50,640,704,1040,1120⟩)
       (.axis 49
        (.aspect 736
         (.leaf .mixed ⟨48,49,704,736,1040,1120⟩)
         (.leaf .mixed ⟨48,49,736,768,1040,1120⟩))
        (.leaf .mixed ⟨50,50,704,768,1040,1120⟩)))
      (.aspect 832
       (.ratio 1080
        (.leaf .wide ⟨48,50,768,832,1040,1080⟩)
        (.leaf .mixed ⟨48,50,768,832,1080,1120⟩))
       (.leaf .mixed ⟨48,50,832,896,1040,1120⟩)))
     (.axis 52
      (.aspect 832
       (.leaf .mixed ⟨51,52,640,832,1040,1120⟩)
       (.leaf .mixed ⟨51,52,832,896,1040,1120⟩))
      (.axis 56
       (.aspect 768
        (.leaf .mixed ⟨53,56,640,768,1040,1120⟩)
        (.leaf .mixed ⟨53,56,768,896,1040,1120⟩))
       (.aspect 768
        (.leaf .mixed ⟨57,64,640,768,1040,1120⟩)
        (.leaf .mixed ⟨57,64,768,896,1040,1120⟩)))))
    (.aspect 1280
     (.axis 56
      (.leaf .mixed ⟨48,56,896,1280,1040,1120⟩)
      (.leaf .mixed ⟨57,64,896,1280,1040,1120⟩))
     (.leaf .mixed ⟨48,64,1280,12800,1040,1120⟩))))

theorem layer13_ok : layer13.check (root 13) = true := by decide +kernel

def layer14 : Tree :=
  (.aspect 1024
   (.aspect 640
    (.leaf .wide ⟨48,64,32,640,1120,1200⟩)
    (.axis 56
     (.aspect 704
      (.leaf .wide ⟨48,56,640,704,1120,1200⟩)
      (.aspect 768
       (.leaf .mixed ⟨48,56,704,768,1120,1200⟩)
       (.leaf .mixed ⟨48,56,768,1024,1120,1200⟩)))
     (.leaf .mixed ⟨57,64,640,1024,1120,1200⟩)))
   (.aspect 4096
    (.leaf .mixed ⟨48,64,1024,4096,1120,1200⟩)
    (.leaf .mixed ⟨48,64,4096,12800,1120,1200⟩)))

theorem layer14_ok : layer14.check (root 14) = true := by decide +kernel

def layer15 : Tree :=
  (.aspect 1280
   (.leaf .wide ⟨48,64,32,1280,1200,1280⟩)
   (.aspect 5120
    (.axis 56
     (.aspect 1728
      (.aspect 1536
       (.leaf .wide ⟨48,56,1280,1536,1200,1280⟩)
       (.axis 52
        (.aspect 1664
         (.leaf .wide ⟨48,52,1536,1664,1200,1280⟩)
         (.axis 51
          (.leaf .wide ⟨48,51,1664,1728,1200,1280⟩)
          (.ratio 1260
           (.leaf .wide ⟨52,52,1664,1728,1200,1260⟩)
           (.leaf .mixed ⟨52,52,1664,1728,1260,1280⟩))))
        (.axis 54
         (.aspect 1600
          (.leaf .wide ⟨53,54,1536,1600,1200,1280⟩)
          (.axis 53
           (.aspect 1632
            (.leaf .wide ⟨53,53,1600,1632,1200,1280⟩)
            (.ratio 1260
             (.leaf .wide ⟨53,53,1632,1728,1200,1260⟩)
             (.leaf .mixed ⟨53,53,1632,1728,1260,1280⟩)))
           (.leaf .mixed ⟨54,54,1600,1728,1200,1280⟩)))
         (.leaf .mixed ⟨55,56,1536,1728,1200,1280⟩))))
      (.aspect 2816
       (.aspect 2112
        (.axis 53
         (.aspect 1984
          (.aspect 1920
           (.aspect 1792
            (.axis 49
             (.leaf .wide ⟨48,49,1728,1792,1200,1280⟩)
             (.ratio 1260
              (.leaf .wide ⟨50,53,1728,1792,1200,1260⟩)
              (.leaf .mixed ⟨50,53,1728,1792,1260,1280⟩)))
            (.ratio 1260
             (.leaf .wide ⟨48,53,1792,1920,1200,1260⟩)
             (.leaf .mixed ⟨48,53,1792,1920,1260,1280⟩)))
           (.axis 49
            (.ratio 1270
             (.leaf .wide ⟨48,49,1920,1984,1200,1270⟩)
             (.leaf .mixed ⟨48,49,1920,1984,1270,1280⟩))
            (.ratio 1265
             (.leaf .wide ⟨50,53,1920,1984,1200,1265⟩)
             (.leaf .mixed ⟨50,53,1920,1984,1265,1280⟩))))
          (.aspect 2048
           (.ratio 1265
            (.leaf .wide ⟨48,53,1984,2048,1200,1265⟩)
            (.leaf .mixed ⟨48,53,1984,2048,1265,1280⟩))
           (.axis 52
            (.ratio 1265
             (.leaf .wide ⟨48,52,2048,2112,1200,1265⟩)
             (.leaf .mixed ⟨48,52,2048,2112,1265,1280⟩))
            (.ratio 1260
             (.leaf .wide ⟨53,53,2048,2112,1200,1260⟩)
             (.leaf .mixed ⟨53,53,2048,2112,1260,1280⟩)))))
         (.leaf .mixed ⟨54,56,1728,2432,1200,1280⟩))
        (.axis 50
         (.aspect 2176
          (.axis 49
           (.ratio 1265
            (.leaf .wide ⟨48,49,2112,2176,1200,1265⟩)
            (.leaf .mixed ⟨48,49,2112,2176,1265,1280⟩))
           (.ratio 1245
            (.leaf .wide ⟨50,50,2112,2176,1200,1245⟩)
            (.leaf .mixed ⟨50,50,2112,2176,1245,1280⟩)))
          (.aspect 2432
           (.axis 49
            (.aspect 2240
             (.axis 48
              (.ratio 1255
               (.leaf .wide ⟨48,48,2176,2240,1200,1255⟩)
               (.leaf .mixed ⟨48,48,2176,2240,1255,1280⟩))
              (.ratio 1240
               (.leaf .wide ⟨49,49,2176,2240,1200,1240⟩)
               (.leaf .mixed ⟨49,49,2176,2240,1240,1280⟩)))
             (.aspect 2304
              (.axis 48
               (.leaf .mixed ⟨48,48,2240,2304,1200,1280⟩)
               (.leaf .mixed ⟨49,49,2240,2304,1200,1280⟩))
              (.ratio 1240
               (.leaf .wide ⟨48,49,2304,2432,1200,1240⟩)
               (.leaf .mixed ⟨48,49,2304,2432,1240,1280⟩))))
            (.leaf .mixed ⟨50,50,2176,2432,1200,1280⟩))
           (.aspect 2560
            (.ratio 1240
             (.leaf .wide ⟨48,50,2432,2560,1200,1240⟩)
             (.leaf .mixed ⟨48,50,2432,2560,1240,1280⟩))
            (.leaf .mixed ⟨48,50,2560,2816,1200,1280⟩))))
         (.axis 52
          (.aspect 2176
           (.ratio 1240
            (.leaf .wide ⟨51,53,2112,2176,1200,1240⟩)
            (.axis 51
             (.leaf .mixed ⟨51,51,2112,2176,1240,1280⟩)
             (.leaf .mixed ⟨52,52,2112,2176,1240,1280⟩)))
           (.aspect 2240
            (.axis 51
             (.leaf .mixed ⟨51,51,2176,2240,1200,1280⟩)
             (.leaf .mixed ⟨52,52,2176,2240,1200,1280⟩))
            (.leaf .mixed ⟨51,52,2240,2816,1200,1280⟩)))
          (.aspect 2432
           (.axis 53
            (.aspect 2304
             (.ratio 1240
              (.aspect 2176
               (.leaf .wide ⟨51,53,2112,2176,1200,1240⟩)
               (.leaf .wide ⟨53,53,2176,2304,1200,1240⟩))
              (.leaf .mixed ⟨53,53,2112,2304,1240,1280⟩))
             (.leaf .mixed ⟨53,53,2304,2432,1200,1280⟩))
            (.leaf .mixed ⟨54,56,1728,2432,1200,1280⟩))
           (.aspect 2560
            (.axis 54
             (.leaf .mixed ⟨53,54,2432,2560,1200,1280⟩)
             (.leaf .mixed ⟨55,56,2432,2560,1200,1280⟩))
            (.ratio 1240
             (.leaf .wide ⟨53,56,2560,2816,1200,1240⟩)
             (.leaf .mixed ⟨53,56,2560,2816,1240,1280⟩)))))))
       (.aspect 3584
        (.axis 52
         (.leaf .mixed ⟨48,52,2816,3584,1200,1280⟩)
         (.leaf .mixed ⟨53,56,2816,3584,1200,1280⟩))
        (.leaf .mixed ⟨48,56,3584,5120,1200,1280⟩))))
     (.leaf .mixed ⟨57,64,1280,5120,1200,1280⟩))
    (.leaf .mixed ⟨48,64,5120,12800,1200,1280⟩)))

theorem layer15_ok : layer15.check (root 15) = true := by decide +kernel

def layer16 : Tree :=
  (.aspect 4096
   (.aspect 1024
    (.leaf .wide ⟨48,64,32,1024,1280,1360⟩)
    (.axis 56
     (.aspect 1728
      (.aspect 1280
       (.leaf .wide ⟨48,56,1024,1280,1280,1360⟩)
       (.axis 52
        (.aspect 1664
         (.aspect 1408
          (.leaf .wide ⟨48,52,1280,1408,1280,1360⟩)
          (.axis 50
           (.aspect 1600
            (.aspect 1536
             (.leaf .wide ⟨48,50,1408,1536,1280,1360⟩)
             (.axis 49
              (.aspect 1568
               (.leaf .wide ⟨48,49,1536,1568,1280,1360⟩)
               (.axis 48
                (.leaf .wide ⟨48,48,1568,1600,1280,1360⟩)
                (.ratio 1320
                 (.leaf .wide ⟨49,49,1568,1600,1280,1320⟩)
                 (.leaf .mixed ⟨49,49,1568,1600,1320,1360⟩))))
              (.ratio 1320
               (.leaf .wide ⟨50,50,1536,1600,1280,1320⟩)
               (.leaf .mixed ⟨50,50,1536,1600,1320,1360⟩))))
            (.ratio 1320
             (.leaf .wide ⟨48,50,1600,1664,1280,1320⟩)
             (.axis 48
              (.leaf .mixed ⟨48,48,1600,1664,1320,1360⟩)
              (.leaf .mixed ⟨49,50,1600,1664,1320,1360⟩))))
           (.aspect 1504
            (.aspect 1472
             (.leaf .wide ⟨51,52,1408,1472,1280,1360⟩)
             (.axis 51
              (.leaf .wide ⟨51,51,1472,1504,1280,1360⟩)
              (.ratio 1320
               (.leaf .wide ⟨52,52,1472,1504,1280,1320⟩)
               (.leaf .mixed ⟨52,52,1472,1504,1320,1360⟩))))
            (.ratio 1320
             (.leaf .wide ⟨51,52,1504,1664,1280,1320⟩)
             (.leaf .mixed ⟨51,52,1504,1664,1320,1360⟩)))))
         (.ratio 1320
          (.leaf .wide ⟨48,52,1664,1728,1280,1320⟩)
          (.axis 49
           (.leaf .mixed ⟨48,49,1664,1728,1320,1360⟩)
           (.leaf .mixed ⟨50,52,1664,1728,1320,1360⟩))))
        (.aspect 1344
         (.leaf .wide ⟨53,56,1280,1344,1280,1360⟩)
         (.axis 54
          (.aspect 1600
           (.aspect 1440
            (.leaf .wide ⟨53,54,1344,1440,1280,1360⟩)
            (.ratio 1320
             (.leaf .wide ⟨53,54,1440,1600,1280,1320⟩)
             (.leaf .mixed ⟨53,54,1440,1600,1320,1360⟩)))
           (.aspect 1664
            (.leaf .mixed ⟨53,54,1600,1664,1280,1360⟩)
            (.leaf .mixed ⟨53,54,1664,1728,1280,1360⟩)))
          (.leaf .mixed ⟨55,56,1344,1728,1280,1360⟩)))))
      (.aspect 1920
       (.axis 51
        (.ratio 1320
         (.leaf .wide ⟨48,51,1728,1920,1280,1320⟩)
         (.aspect 1856
          (.axis 49
           (.leaf .mixed ⟨48,49,1728,1856,1320,1360⟩)
           (.leaf .mixed ⟨50,51,1728,1856,1320,1360⟩))
          (.axis 50
           (.leaf .mixed ⟨48,50,1856,1920,1320,1360⟩)
           (.leaf .mixed ⟨51,51,1856,1920,1320,1360⟩))))
        (.axis 52
         (.aspect 1792
          (.leaf .mixed ⟨52,52,1728,1792,1280,1360⟩)
          (.leaf .mixed ⟨52,52,1792,1920,1280,1360⟩))
         (.ratio 1320
          (.leaf .wide ⟨53,56,1728,1920,1280,1320⟩)
          (.leaf .mixed ⟨53,56,1728,1920,1320,1360⟩))))
       (.aspect 3072
        (.axis 52
         (.aspect 2112
          (.axis 51
           (.aspect 2048
            (.axis 48
             (.leaf .mixed ⟨48,48,1920,2048,1280,1360⟩)
             (.aspect 1984
              (.ratio 1320
               (.leaf .wide ⟨49,51,1920,1984,1280,1320⟩)
               (.leaf .mixed ⟨49,51,1920,1984,1320,1360⟩))
              (.axis 49
               (.leaf .mixed ⟨49,49,1984,2048,1280,1360⟩)
               (.ratio 1320
                (.leaf .wide ⟨50,51,1984,2048,1280,1320⟩)
                (.leaf .mixed ⟨50,51,1984,2048,1320,1360⟩)))))
            (.ratio 1320
             (.leaf .wide ⟨48,51,2048,2112,1280,1320⟩)
             (.axis 50
              (.leaf .mixed ⟨48,50,2048,2112,1320,1360⟩)
              (.leaf .mixed ⟨51,51,2048,2112,1320,1360⟩))))
           (.leaf .mixed ⟨52,52,1920,2112,1280,1360⟩))
          (.aspect 2560
           (.axis 50
            (.aspect 2432
             (.axis 49
              (.ratio 1320
               (.leaf .wide ⟨48,49,2112,2432,1280,1320⟩)
               (.leaf .mixed ⟨48,49,2112,2432,1320,1360⟩))
              (.leaf .mixed ⟨50,50,2112,2432,1280,1360⟩))
             (.ratio 1320
              (.leaf .wide ⟨48,50,2432,2560,1280,1320⟩)
              (.leaf .mixed ⟨48,50,2432,2560,1320,1360⟩)))
            (.aspect 2304
             (.ratio 1320
              (.leaf .wide ⟨51,52,2112,2304,1280,1320⟩)
              (.leaf .mixed ⟨51,52,2112,2304,1320,1360⟩))
             (.leaf .mixed ⟨51,52,2304,2560,1280,1360⟩)))
           (.aspect 2816
            (.ratio 1320
             (.leaf .wide ⟨48,52,2560,2816,1280,1320⟩)
             (.leaf .mixed ⟨48,52,2560,2816,1320,1360⟩))
            (.leaf .mixed ⟨48,52,2816,3072,1280,1360⟩))))
         (.aspect 2304
          (.leaf .mixed ⟨53,56,1920,2304,1280,1360⟩)
          (.leaf .mixed ⟨53,56,2304,3072,1280,1360⟩)))
        (.ratio 1320
         (.leaf .wide ⟨48,56,3072,4096,1280,1320⟩)
         (.leaf .mixed ⟨48,56,3072,4096,1320,1360⟩)))))
     (.leaf .mixed ⟨57,64,1024,4096,1280,1360⟩)))
   (.aspect 8192
    (.leaf .mixed ⟨48,64,4096,8192,1280,1360⟩)
    (.leaf .mixed ⟨48,64,8192,12800,1280,1360⟩)))

theorem layer16_ok : layer16.check (root 16) = true := by decide +kernel

def layer17 : Tree :=
  (.aspect 2816
   (.aspect 1280
    (.leaf .wide ⟨48,64,32,1280,1360,1440⟩)
    (.axis 60
     (.axis 52
      (.aspect 1664
       (.aspect 1536
        (.leaf .wide ⟨48,56,1280,1536,1360,1440⟩)
        (.leaf .wide ⟨48,52,1536,1664,1360,1440⟩))
       (.axis 50
        (.aspect 1920
         (.aspect 1728
          (.leaf .wide ⟨48,50,1664,1728,1360,1440⟩)
          (.axis 49
           (.leaf .mixed ⟨48,49,1728,1920,1360,1440⟩)
           (.leaf .mixed ⟨50,50,1728,1920,1360,1440⟩)))
         (.aspect 2048
          (.ratio 1400
           (.leaf .wide ⟨48,50,1920,2048,1360,1400⟩)
           (.leaf .mixed ⟨48,50,1920,2048,1400,1440⟩))
          (.leaf .mixed ⟨48,50,2048,2816,1360,1440⟩)))
        (.aspect 1792
         (.ratio 1400
          (.leaf .wide ⟨51,52,1664,1792,1360,1400⟩)
          (.leaf .mixed ⟨51,52,1664,1792,1400,1440⟩))
         (.leaf .mixed ⟨51,52,1792,2816,1360,1440⟩))))
      (.aspect 1632
       (.aspect 1536
        (.axis 56
         (.leaf .wide ⟨48,56,1280,1536,1360,1440⟩)
         (.aspect 1408
          (.leaf .wide ⟨57,60,1280,1408,1360,1440⟩)
          (.aspect 1504
           (.axis 58
            (.leaf .wide ⟨57,58,1408,1504,1360,1440⟩)
            (.aspect 1440
             (.leaf .wide ⟨59,60,1408,1440,1360,1440⟩)
             (.axis 59
              (.aspect 1472
               (.leaf .wide ⟨59,59,1440,1472,1360,1440⟩)
               (.ratio 1420
                (.leaf .wide ⟨59,59,1472,1504,1360,1420⟩)
                (.leaf .mixed ⟨59,59,1472,1504,1420,1440⟩)))
              (.leaf .mixed ⟨60,60,1440,2176,1360,1440⟩))))
           (.axis 57
            (.leaf .wide ⟨57,57,1504,1536,1360,1440⟩)
            (.axis 59
             (.ratio 1420
              (.leaf .wide ⟨58,59,1504,1536,1360,1420⟩)
              (.leaf .mixed ⟨58,59,1504,1536,1420,1440⟩))
             (.leaf .mixed ⟨60,60,1440,2176,1360,1440⟩))))))
        (.axis 54
         (.leaf .wide ⟨53,54,1536,1632,1360,1440⟩)
         (.axis 59
          (.aspect 1568
           (.axis 56
            (.leaf .wide ⟨55,56,1536,1568,1360,1440⟩)
            (.ratio 1420
             (.leaf .wide ⟨57,59,1536,1568,1360,1420⟩)
             (.leaf .mixed ⟨57,59,1536,1568,1420,1440⟩)))
           (.aspect 1600
            (.axis 55
             (.leaf .wide ⟨55,55,1568,1600,1360,1440⟩)
             (.ratio 1420
              (.leaf .wide ⟨56,59,1568,1600,1360,1420⟩)
              (.leaf .mixed ⟨56,59,1568,1600,1420,1440⟩)))
            (.ratio 1420
             (.leaf .wide ⟨55,59,1600,1632,1360,1420⟩)
             (.leaf .mixed ⟨55,59,1600,1632,1420,1440⟩))))
          (.leaf .mixed ⟨60,60,1440,2176,1360,1440⟩))))
       (.axis 54
        (.aspect 1792
         (.axis 53
          (.leaf .mixed ⟨53,53,1632,1792,1360,1440⟩)
          (.leaf .mixed ⟨54,54,1632,1792,1360,1440⟩))
         (.aspect 1920
          (.ratio 1400
           (.leaf .wide ⟨53,54,1792,1920,1360,1400⟩)
           (.leaf .mixed ⟨53,54,1792,1920,1400,1440⟩))
          (.aspect 2560
           (.leaf .mixed ⟨53,54,1920,2560,1360,1440⟩)
           (.leaf .mixed ⟨53,56,2560,2816,1360,1440⟩))))
        (.aspect 2176
         (.axis 59
          (.aspect 1728
           (.axis 55
            (.aspect 1696
             (.ratio 1400
              (.leaf .wide ⟨55,55,1632,1696,1360,1400⟩)
              (.leaf .mixed ⟨55,55,1632,1696,1400,1440⟩))
             (.leaf .mixed ⟨55,55,1696,1792,1360,1440⟩))
            (.ratio 1420
             (.leaf .wide ⟨56,59,1632,1728,1360,1420⟩)
             (.leaf .mixed ⟨56,59,1632,1728,1420,1440⟩)))
           (.axis 56
            (.aspect 1792
             (.axis 55
              (.leaf .mixed ⟨55,55,1696,1792,1360,1440⟩)
              (.ratio 1400
               (.leaf .wide ⟨56,56,1728,1792,1360,1400⟩)
               (.leaf .mixed ⟨56,56,1728,1792,1400,1440⟩)))
             (.aspect 1920
              (.axis 55
               (.leaf .mixed ⟨55,55,1792,1920,1360,1440⟩)
               (.leaf .mixed ⟨56,56,1792,1920,1360,1440⟩))
              (.aspect 2048
               (.ratio 1400
                (.leaf .wide ⟨55,56,1920,2048,1360,1400⟩)
                (.leaf .mixed ⟨55,56,1920,2048,1400,1440⟩))
               (.leaf .mixed ⟨55,56,2048,2560,1360,1440⟩))))
            (.aspect 1824
             (.ratio 1420
              (.leaf .wide ⟨57,59,1728,1824,1360,1420⟩)
              (.leaf .mixed ⟨57,59,1728,1824,1420,1440⟩))
             (.axis 57
              (.aspect 1920
               (.ratio 1400
                (.leaf .wide ⟨57,57,1824,1920,1360,1400⟩)
                (.leaf .mixed ⟨57,57,1824,1920,1400,1440⟩))
               (.leaf .mixed ⟨57,57,1920,2176,1360,1440⟩))
              (.aspect 1984
               (.ratio 1420
                (.leaf .wide ⟨58,59,1824,1984,1360,1420⟩)
                (.leaf .mixed ⟨58,59,1824,1984,1420,1440⟩))
               (.aspect 2048
                (.axis 58
                 (.ratio 1400
                  (.leaf .wide ⟨58,58,1984,2048,1360,1400⟩)
                  (.leaf .mixed ⟨58,58,1984,2112,1400,1440⟩))
                 (.ratio 1420
                  (.leaf .wide ⟨59,59,1984,2048,1360,1420⟩)
                  (.leaf .mixed ⟨59,59,1984,2048,1420,1440⟩)))
                (.ratio 1400
                 (.leaf .wide ⟨58,59,2048,2176,1360,1400⟩)
                 (.aspect 2112
                  (.axis 58
                   (.leaf .mixed ⟨58,58,1984,2112,1400,1440⟩)
                   (.leaf .mixed ⟨59,59,2048,2112,1400,1440⟩))
                  (.leaf .mixed ⟨58,59,2112,2176,1400,1440⟩)))))))))
          (.leaf .mixed ⟨60,60,1440,2176,1360,1440⟩))
         (.axis 56
          (.aspect 2560
           (.leaf .mixed ⟨55,56,2048,2560,1360,1440⟩)
           (.leaf .mixed ⟨53,56,2560,2816,1360,1440⟩))
          (.aspect 2304
           (.ratio 1400
            (.leaf .wide ⟨57,60,2176,2304,1360,1400⟩)
            (.axis 58
             (.leaf .mixed ⟨57,58,2176,2304,1400,1440⟩)
             (.leaf .mixed ⟨59,60,2176,2304,1400,1440⟩)))
           (.aspect 2432
            (.axis 58
             (.leaf .mixed ⟨57,58,2304,2432,1360,1440⟩)
             (.leaf .mixed ⟨59,60,2304,2432,1360,1440⟩))
            (.leaf .mixed ⟨57,60,2432,2816,1360,1440⟩))))))))
     (.leaf .mixed ⟨61,64,1280,2816,1360,1440⟩)))
   (.aspect 5120
    (.axis 56
     (.aspect 3072
      (.axis 50
       (.leaf .mixed ⟨48,50,2816,3072,1360,1440⟩)
       (.leaf .mixed ⟨51,56,2816,3072,1360,1440⟩))
      (.aspect 3584
       (.axis 52
        (.leaf .mixed ⟨48,52,3072,3584,1360,1440⟩)
        (.leaf .mixed ⟨53,56,3072,3584,1360,1440⟩))
       (.leaf .mixed ⟨48,56,3584,5120,1360,1440⟩)))
     (.leaf .mixed ⟨57,64,2816,5120,1360,1440⟩))
    (.aspect 6144
     (.ratio 1400
      (.leaf .mixed ⟨48,64,5120,6144,1360,1400⟩)
      (.leaf .mixed ⟨48,64,5120,6144,1400,1440⟩))
     (.leaf .mixed ⟨48,64,6144,12800,1360,1440⟩))))

theorem layer17_ok : layer17.check (root 17) = true := by decide +kernel

def layer18 : Tree :=
  (.aspect 1536
   (.leaf .wide ⟨48,64,32,1536,1440,1520⟩)
   (.aspect 6144
    (.axis 56
     (.aspect 4096
      (.axis 52
       (.aspect 1792
        (.leaf .wide ⟨48,52,1536,1792,1440,1520⟩)
        (.aspect 2560
         (.axis 50
          (.aspect 1920
           (.leaf .wide ⟨48,50,1792,1920,1440,1520⟩)
           (.leaf .mixed ⟨48,50,1920,2560,1440,1520⟩))
          (.leaf .mixed ⟨51,52,1792,2560,1440,1520⟩))
         (.leaf .mixed ⟨48,52,2560,4096,1440,1520⟩)))
       (.aspect 1664
        (.leaf .wide ⟨53,56,1536,1664,1440,1520⟩)
        (.aspect 2048
         (.ratio 1480
          (.leaf .wide ⟨53,56,1664,2048,1440,1480⟩)
          (.leaf .mixed ⟨53,56,1664,2048,1480,1520⟩))
         (.leaf .mixed ⟨53,56,2048,4096,1440,1520⟩))))
      (.leaf .mixed ⟨48,56,4096,6144,1440,1520⟩))
     (.aspect 1792
      (.ratio 1480
       (.leaf .wide ⟨57,64,1536,1792,1440,1480⟩)
       (.leaf .mixed ⟨57,64,1536,1792,1480,1520⟩))
      (.aspect 2048
       (.leaf .mixed ⟨57,64,1792,2048,1440,1520⟩)
       (.aspect 3072
        (.leaf .mixed ⟨57,64,2048,3072,1440,1520⟩)
        (.leaf .mixed ⟨57,64,3072,6144,1440,1520⟩)))))
    (.leaf .mixed ⟨48,64,6144,12800,1440,1520⟩)))

theorem layer18_ok : layer18.check (root 18) = true := by decide +kernel

def layer19 : Tree :=
  (.aspect 5120
   (.aspect 1536
    (.leaf .wide ⟨48,64,32,1536,1520,1600⟩)
    (.axis 56
     (.aspect 1792
      (.leaf .wide ⟨48,56,1536,1792,1520,1600⟩)
      (.axis 52
       (.aspect 2304
        (.aspect 2048
         (.leaf .wide ⟨48,52,1792,2048,1520,1600⟩)
         (.axis 48
          (.leaf .wide ⟨48,48,2048,2304,1520,1600⟩)
          (.leaf .mixed ⟨49,52,2048,2304,1520,1600⟩)))
        (.aspect 2816
         (.leaf .mixed ⟨48,52,2304,2816,1520,1600⟩)
         (.leaf .mixed ⟨48,52,2816,5120,1520,1600⟩)))
       (.aspect 4096
        (.leaf .mixed ⟨53,56,1792,4096,1520,1600⟩)
        (.leaf .mixed ⟨53,64,4096,5120,1520,1600⟩))))
     (.aspect 3072
      (.aspect 1664
       (.leaf .wide ⟨57,64,1536,1664,1520,1600⟩)
       (.axis 60
        (.leaf .mixed ⟨57,60,1664,3072,1520,1600⟩)
        (.aspect 1792
         (.aspect 1728
          (.leaf .wide ⟨61,64,1664,1728,1520,1600⟩)
          (.axis 62
           (.leaf .mixed ⟨61,62,1728,1792,1520,1600⟩)
           (.leaf .mixed ⟨63,64,1728,1792,1520,1600⟩)))
         (.aspect 1920
          (.ratio 1560
           (.leaf .wide ⟨61,64,1792,1920,1520,1560⟩)
           (.leaf .mixed ⟨61,64,1792,1920,1560,1600⟩))
          (.leaf .mixed ⟨61,64,1920,3072,1520,1600⟩)))))
      (.aspect 4096
       (.leaf .mixed ⟨57,64,3072,4096,1520,1600⟩)
       (.leaf .mixed ⟨53,64,4096,5120,1520,1600⟩)))))
   (.aspect 8192
    (.axis 56
     (.leaf .mixed ⟨48,56,5120,8192,1520,1600⟩)
     (.leaf .mixed ⟨57,64,5120,8192,1520,1600⟩))
    (.leaf .mixed ⟨48,64,8192,12800,1520,1600⟩)))

theorem layer19_ok : layer19.check (root 19) = true := by decide +kernel

def layer20 : Tree :=
  (.aspect 5120
   (.aspect 2048
    (.leaf .wide ⟨48,64,32,2048,1600,1680⟩)
    (.axis 52
     (.aspect 2304
      (.leaf .wide ⟨48,56,2048,2304,1600,1680⟩)
      (.aspect 2560
       (.leaf .wide ⟨48,52,2304,2560,1600,1680⟩)
       (.leaf .mixed ⟨48,52,2560,5120,1600,1680⟩)))
     (.aspect 4096
      (.axis 56
       (.aspect 2304
        (.leaf .wide ⟨48,56,2048,2304,1600,1680⟩)
        (.leaf .mixed ⟨53,56,2304,4096,1600,1680⟩))
       (.leaf .mixed ⟨57,64,2048,4096,1600,1680⟩))
      (.leaf .mixed ⟨53,64,4096,5120,1600,1680⟩))))
   (.aspect 6144
    (.axis 50
     (.leaf .mixed ⟨48,50,5120,6144,1600,1680⟩)
     (.leaf .mixed ⟨51,64,5120,6144,1600,1680⟩))
    (.aspect 8192
     (.axis 56
      (.leaf .mixed ⟨48,56,6144,8192,1600,1680⟩)
      (.leaf .mixed ⟨57,64,6144,8192,1600,1680⟩))
     (.leaf .mixed ⟨48,64,8192,12800,1600,1680⟩))))

theorem layer20_ok : layer20.check (root 20) = true := by decide +kernel

def layer21 : Tree :=
  (.aspect 2048
   (.leaf .wide ⟨48,64,32,2048,1680,1760⟩)
   (.axis 56
    (.aspect 5120
     (.aspect 2560
      (.leaf .wide ⟨48,56,2048,2560,1680,1760⟩)
      (.axis 52
       (.aspect 3072
        (.leaf .wide ⟨48,52,2560,3072,1680,1760⟩)
        (.leaf .mixed ⟨48,52,3072,5120,1680,1760⟩))
       (.leaf .mixed ⟨53,56,2560,5120,1680,1760⟩)))
     (.aspect 8192
      (.leaf .mixed ⟨48,56,5120,8192,1680,1760⟩)
      (.leaf .mixed ⟨48,56,8192,12800,1680,1760⟩)))
    (.leaf .mixed ⟨57,64,2048,12800,1680,1760⟩)))

theorem layer21_ok : layer21.check (root 21) = true := by decide +kernel

def layer22 : Tree :=
  (.aspect 2560
   (.leaf .wide ⟨48,64,32,2560,1760,1840⟩)
   (.axis 56
    (.aspect 5120
     (.aspect 3072
      (.leaf .wide ⟨48,56,2560,3072,1760,1840⟩)
      (.axis 52
       (.leaf .wide ⟨48,52,3072,5120,1760,1840⟩)
       (.leaf .mixed ⟨53,56,3072,5120,1760,1840⟩)))
     (.aspect 6144
      (.ratio 1800
       (.leaf .wide ⟨48,56,5120,6144,1760,1800⟩)
       (.leaf .mixed ⟨48,56,5120,6144,1800,1840⟩))
      (.leaf .mixed ⟨48,56,6144,12800,1760,1840⟩)))
    (.leaf .mixed ⟨57,64,2560,12800,1760,1840⟩)))

theorem layer22_ok : layer22.check (root 22) = true := by decide +kernel

def layer23 : Tree :=
  (.aspect 10496
   (.aspect 3072
    (.leaf .wide ⟨48,64,32,3072,1840,1920⟩)
    (.axis 52
     (.aspect 4608
      (.leaf .wide ⟨48,56,3072,4608,1840,1920⟩)
      (.leaf .empty ⟨48,52,4608,10496,1840,1920⟩))
     (.aspect 5120
      (.axis 56
       (.aspect 4608
        (.leaf .wide ⟨48,56,3072,4608,1840,1920⟩)
        (.leaf .mixed ⟨53,56,4608,5120,1840,1920⟩))
       (.leaf .mixed ⟨57,64,3072,5120,1840,1920⟩))
      (.leaf .mixed ⟨53,64,5120,10496,1840,1920⟩))))
   (.axis 48
    (.leaf .empty ⟨48,48,10496,12800,1840,1920⟩)
    (.leaf .mixed ⟨49,64,10496,12800,1840,1920⟩)))

theorem layer23_ok : layer23.check (root 23) = true := by decide +kernel

def layer24 : Tree :=
  (.aspect 4096
   (.leaf .wide ⟨48,64,32,4096,1920,2000⟩)
   (.axis 56
    (.leaf .empty ⟨48,56,4096,12800,1920,2000⟩)
    (.leaf .mixed ⟨57,64,4096,12800,1920,2000⟩)))

theorem layer24_ok : layer24.check (root 24) = true := by decide +kernel

def layer25 : Tree :=
  (.aspect 4096
   (.leaf .wide ⟨48,64,32,4096,2000,2080⟩)
   (.axis 56
    (.leaf .empty ⟨48,56,4096,12800,2000,2080⟩)
    (.leaf .mixed ⟨57,64,4096,12800,2000,2080⟩)))

theorem layer25_ok : layer25.check (root 25) = true := by decide +kernel

def layer26 : Tree :=
  (.aspect 5120
   (.leaf .wide ⟨48,64,32,5120,2080,2160⟩)
   (.axis 56
    (.leaf .empty ⟨48,56,5120,12800,2080,2160⟩)
    (.leaf .mixed ⟨57,64,5120,12800,2080,2160⟩)))

theorem layer26_ok : layer26.check (root 26) = true := by decide +kernel

def layer27 : Tree :=
  (.aspect 4096
   (.leaf .wide ⟨48,64,32,4096,2160,2240⟩)
   (.leaf .wide ⟨48,64,4096,12800,2160,2240⟩))

theorem layer27_ok : layer27.check (root 27) = true := by decide +kernel

def layer28 : Tree :=
  (.aspect 4096
   (.leaf .wide ⟨48,64,32,4096,2240,2320⟩)
   (.leaf .empty ⟨48,64,4096,12800,2240,2320⟩))

theorem layer28_ok : layer28.check (root 28) = true := by decide +kernel

def layer29 : Tree :=
  (.aspect 4096
   (.leaf .wide ⟨48,64,32,4096,2320,2400⟩)
   (.leaf .empty ⟨48,64,4096,12800,2320,2400⟩))

theorem layer29_ok : layer29.check (root 29) = true := by decide +kernel

def layer30 : Tree :=
  (.aspect 8192
   (.leaf .wide ⟨48,64,32,8192,2400,2480⟩)
   (.leaf .empty ⟨48,64,8192,12800,2400,2480⟩))

theorem layer30_ok : layer30.check (root 30) = true := by decide +kernel

def layer31 : Tree :=
  (.aspect 8192
   (.leaf .wide ⟨48,64,32,8192,2480,2560⟩)
   (.leaf .empty ⟨48,64,8192,12800,2480,2560⟩))

theorem layer31_ok : layer31.check (root 31) = true := by decide +kernel

def layers : Nat → Tree
  | 1 => layer1
  | 2 => layer2
  | 3 => layer3
  | 4 => layer4
  | 5 => layer5
  | 6 => layer6
  | 7 => layer7
  | 8 => layer8
  | 9 => layer9
  | 10 => layer10
  | 11 => layer11
  | 12 => layer12
  | 13 => layer13
  | 14 => layer14
  | 15 => layer15
  | 16 => layer16
  | 17 => layer17
  | 18 => layer18
  | 19 => layer19
  | 20 => layer20
  | 21 => layer21
  | 22 => layer22
  | 23 => layer23
  | 24 => layer24
  | 25 => layer25
  | 26 => layer26
  | 27 => layer27
  | 28 => layer28
  | 29 => layer29
  | 30 => layer30
  | 31 => layer31
  | _ => .leaf .empty ⟨0,0,0,0,0,0⟩

theorem checked : ∀ s : Nat, 1≤s → s≤31 → (layers s).check (root s) = true
  | 0,h,_ => by omega
  | 1,_,_ => layer1_ok
  | 2,_,_ => layer2_ok
  | 3,_,_ => layer3_ok
  | 4,_,_ => layer4_ok
  | 5,_,_ => layer5_ok
  | 6,_,_ => layer6_ok
  | 7,_,_ => layer7_ok
  | 8,_,_ => layer8_ok
  | 9,_,_ => layer9_ok
  | 10,_,_ => layer10_ok
  | 11,_,_ => layer11_ok
  | 12,_,_ => layer12_ok
  | 13,_,_ => layer13_ok
  | 14,_,_ => layer14_ok
  | 15,_,_ => layer15_ok
  | 16,_,_ => layer16_ok
  | 17,_,_ => layer17_ok
  | 18,_,_ => layer18_ok
  | 19,_,_ => layer19_ok
  | 20,_,_ => layer20_ok
  | 21,_,_ => layer21_ok
  | 22,_,_ => layer22_ok
  | 23,_,_ => layer23_ok
  | 24,_,_ => layer24_ok
  | 25,_,_ => layer25_ok
  | 26,_,_ => layer26_ok
  | 27,_,_ => layer27_ok
  | 28,_,_ => layer28_ok
  | 29,_,_ => layer29_ok
  | 30,_,_ => layer30_ok
  | 31,_,_ => layer31_ok
  | _+32,_,h => by omega

/-- Every residual point reaches a concrete nonempty leaf of one of the
three remaining types. No floating comparisons or unproved coverage inputs. -/
theorem covered {a b c E R : Nat} (hs : Strict a b c) (ha : 48≤a)
    (hu : a≤64) (hb : b<400*a) (hc : L a b≤c) (he : 3*b<E)
    (hr : E+R=a*b) (hR : E*c≤R*L a b)
    (hy : E / L a b * L a b<E)
    (hgap : 4*a≤b → b<3*(c-L a b)) :
    ∃ k p, (layers (E / L a b)).has k p ∧ p.contains a b (L a b) E ∧ k ≠ .empty := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := point hs ha hu hb hc he hr hR hy hgap
  exact Tree.route _ (checked _ h₁ h₂) h₃ (by unfold L;omega) he h₄

#print axioms checked
#print axioms covered
end RectangularH3.FortyEight.Route65
