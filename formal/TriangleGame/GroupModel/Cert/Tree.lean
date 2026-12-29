module

public import TriangleGame.GroupModel.Quad
public import TriangleGame.GroupModel.Cert.Part0
public import TriangleGame.GroupModel.Cert.Part1
public import TriangleGame.GroupModel.Cert.Part2
public import TriangleGame.GroupModel.Cert.Part3
public import TriangleGame.GroupModel.Cert.Part4
public import TriangleGame.GroupModel.Cert.Part5
public import TriangleGame.GroupModel.Cert.Part6
public import TriangleGame.GroupModel.Cert.Part7
public import TriangleGame.GroupModel.Cert.Part8
public import TriangleGame.GroupModel.Cert.Part9
public import TriangleGame.GroupModel.Cert.Part10
public import TriangleGame.GroupModel.Cert.Part11

/-! The squares of the certificate cover everything. Written by `gen/emit.py`. -/

@[expose] public section

namespace TriangleGame.GroupModel.Cert

theorem sq_all : Sq 0 0 512 :=
 (Sq.split (a := 0) (b := 0) (w := 256)
  (Sq.split (a := 0) (b := 0) (w := 128)
   (Sq.sum (by decide))
   (Sq.order (by decide))
   (Sq.sum (by decide))
   sq0)
  (Sq.order (by decide))
  (Sq.split (a := 256) (b := 0) (w := 128)
   sq1
   sq2
   (Sq.split (a := 384) (b := 0) (w := 64)
    sq3
    sq4
    (Sq.split (a := 448) (b := 0) (w := 32)
     sq5
     sq6
     (Sq.split (a := 480) (b := 0) (w := 16)
      sq7
      sq8
      (Sq.split (a := 496) (b := 0) (w := 8)
       sq9
       sq10
       (Sq.split (a := 504) (b := 0) (w := 4)
        sq11
        sq12
        (Sq.split (a := 508) (b := 0) (w := 2)
         sq13
         sq14
         (Sq.axis (by decide) (by decide))
         (Sq.split (a := 510) (b := 2) (w := 1)
          sq15
          sq16
          sq17
          sq18))
        (Sq.split (a := 508) (b := 4) (w := 2)
         sq19
         sq20
         sq21
         sq22))
       (Sq.split (a := 504) (b := 8) (w := 4)
        sq23
        sq24
        (Sq.split (a := 508) (b := 8) (w := 2)
         sq25
         sq26
         sq27
         sq28)
        (Sq.split (a := 508) (b := 12) (w := 2)
         sq29
         sq30
         sq31
         sq32)))
      (Sq.split (a := 496) (b := 16) (w := 8)
       sq33
       sq34
       (Sq.split (a := 504) (b := 16) (w := 4)
        sq35
        sq36
        sq37
        sq38)
       (Sq.split (a := 504) (b := 24) (w := 4)
        sq39
        sq40
        sq41
        sq42)))
     (Sq.split (a := 480) (b := 32) (w := 16)
      sq43
      (Sq.split (a := 480) (b := 48) (w := 8)
       sq44
       sq45
       sq46
       (Sq.split (a := 488) (b := 56) (w := 4)
        sq47
        sq48
        sq49
        sq50))
      (Sq.split (a := 496) (b := 32) (w := 8)
       sq51
       (Sq.split (a := 496) (b := 40) (w := 4)
        sq52
        sq53
        sq54
        sq55)
       (Sq.split (a := 504) (b := 32) (w := 4)
        sq56
        sq57
        sq58
        sq59)
       sq60)
      (Sq.split (a := 496) (b := 48) (w := 8)
       sq61
       sq62
       sq63
       sq64)))
    (Sq.split (a := 448) (b := 64) (w := 32)
     sq65
     sq66
     (Sq.split (a := 480) (b := 64) (w := 16)
      sq67
      sq68
      (Sq.split (a := 496) (b := 64) (w := 8)
       sq69
       sq70
       sq71
       sq72)
      sq73)
     (Sq.split (a := 480) (b := 96) (w := 16)
      sq74
      sq75
      sq76
      sq77)))
   (Sq.split (a := 384) (b := 128) (w := 64)
    sq78
    sq79
    (Sq.split (a := 448) (b := 128) (w := 32)
     sq80
     sq81
     sq82
     sq83)
    sq84))
  (Sq.split (a := 256) (b := 256) (w := 128)
   (Sq.split (a := 256) (b := 256) (w := 64)
    sq85
    (Sq.order (by decide))
    sq86
    (Sq.split (a := 320) (b := 320) (w := 32)
     sq87
     (Sq.order (by decide))
     sq88
     sq89))
   (Sq.order (by decide))
   (Sq.split (a := 384) (b := 256) (w := 64)
    sq90
    (Sq.split (a := 384) (b := 320) (w := 32)
     sq91
     sq92
     sq93
     sq94)
    sq95
    sq96)
   (Sq.split (a := 384) (b := 384) (w := 64)
    (Sq.split (a := 384) (b := 384) (w := 32)
     sq97
     (Sq.order (by decide))
     sq98
     (Sq.both (r := 83000000000) (ν := 176726907638) (r' := 83000000000) (ν' := 176726907638) (by decide +kernel) (by decide +kernel)
       (by decide) (by decide) (by norm_num)))
    (Sq.order (by decide))
    (Sq.both (r := 61000000000) (ν := 126352459020) (r' := 85000000000) (ν' := 181823529416) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by norm_num))
    (Sq.both (r := 61000000000) (ν := 126352459020) (r' := 61000000000) (ν' := 126352459020) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by norm_num)))))

end TriangleGame.GroupModel.Cert
