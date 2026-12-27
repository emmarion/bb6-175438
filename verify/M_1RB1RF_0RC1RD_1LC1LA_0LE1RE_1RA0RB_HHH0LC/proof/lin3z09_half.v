From L3 Require Import b2_to_e25_far2 c1_to_e25_sim z09_to_z09_at1330.
From BusyCoq Require Import Individual62.
From L3 Require lin3z04_num4.
Import lin3b2_rle lin3s11_tape lin3s14_ltape lin3z04_num4 lin3z09_same.
From Coq Require Import List ZArith NArith.
Import ListNotations.
Local Open Scope N_scope.
Local Notation a := (pair S0).
Local Notation b := (pair S1).
(* The state of level 4's run after 2,588 of its 2,943 moves, written by a program.
   15 times a number is a sum of a few short terms c * 2^e (first list) and of parts c * 1021^i * q^j * 2^e * (a + b * 2^d) * ... (p c i j e l);
   the third form, g.., adds such a sum to an earlier number or to a multiple of it, starting from d_gd.
   1021 = 2^10 - 3 is the factor from one number of a train to the next (x -> 4 x - 3 x / 2^8, then a shift);
   q = 273269653501 = 2^38 - 3 * 2^29 + 9 * 2^18 - 3 is the same for the trains further right.  Where q comes from is not known.
   All this was found by experiment and is only a short way to write the numbers.  Nothing is assumed:
   in lin3z09_run_first the kernel computes that the first part of the run ends in exactly this state.
   Of the left list only the beginning is written out; the rest is still the end of the start's left list (startEnd). *)
Local Infix "@" := pair (at level 40, only parsing).
Local Notation p := part.
Local Open Scope Z_scope.
Local Definition l0 : list (Z * Z * Z) := [(1, 5, 1961); (1, -15, 3923); (1, -255, 7847); (1, -261375, 15691); (1, -68317413375, 31383); (1, -0x3f40d79411447e4ffff, 62763)].
Local Definition l1 : list (Z * Z * Z) := [(1, 5, 1961); (1, -15, 3923); (1, -255, 7847); (1, -261375, 15691)].
Local Definition l2 : list (Z * Z * Z) := [(1, 5, 1961); (1, -15, 3923)].
Local Definition s0 : list (Z * Z) := [24595485 @ 0; 1125 @ 1964; 225 @ 7847; 45 @ 31382; 15 @ 125525].
Local Definition s1 : list (Z * Z) := [2459625 @ 0; 225 @ 1963; 45 @ 7846; 15 @ 31381].
Local Definition s2 : list (Z * Z) := [246039 @ 0; 45 @ 1962; 15 @ 7845].
Local Definition w0 : N := num [(-61431) @ 1; 69903 @ 1538; (-45) @ 1961; 349515 @ 3499]
 [].
Local Definition w1 : N := num [(-170165) @ 0; (-11487393) @ 1530; (-15) @ 1962; (-57436965) @ 3491; (-40939) @ 3923; (-675729) @ 5453; (-15) @ 5884; (-3378645) @ 7414; 11 @ 7845]
 [].
Local Definition w2 : N := num [246039 @ 0; 34462179 @ 1522; 45 @ 1962; 172310895 @ 3483; (-516932685) @ 5445; (-2584663425) @ 7406; 15 @ 7845]
 [].
Local Definition w3 : N := num s2
 [p 34462179 1 0 1514 l2].
Local Definition w4 : N := num s2
 [p 34462179 2 0 1506 l2].
Local Definition w5 : N := num s2
 [p 34462179 3 0 1498 l2].
Local Definition w6 : N := num s2
 [p 34462179 4 0 1490 l2].
Local Definition w7 : N := num s2
 [p 34462179 5 0 1482 l2].
Local Definition w8 : N := num s2
 [p 34462179 6 0 1474 l2].
Local Definition w9 : N := num s2
 [p 34462179 7 0 1466 l2].
Local Definition w10 : N := num s2
 [p 34462179 8 0 1458 l2].
Local Definition w11 : N := num s2
 [p 34462179 9 0 1450 l2].
Local Definition w12 : N := num s2
 [p 34462179 10 0 1442 l2].
Local Definition w13 : N := num s2
 [p 34462179 11 0 1434 l2].
Local Definition w14 : N := num s2
 [p 34462179 12 0 1426 l2].
Local Definition w15 : N := num s2
 [p 34462179 13 0 1418 l2].
Local Definition w16 : N := num s2
 [p 34462179 14 0 1410 l2].
Local Definition w17 : N := num s2
 [p 34462179 15 0 1402 l2].
Local Definition w18 : N := num s2
 [p 34462179 16 0 1394 l2].
Local Definition w19 : N := num s2
 [p 34462179 17 0 1386 l2].
Local Definition w20 : N := num s2
 [p 34462179 18 0 1378 l2].
Local Definition w21 : N := num s2
 [p 34462179 19 0 1370 l2].
Local Definition w22 : N := num s2
 [p 34462179 20 0 1362 l2].
Local Definition w23 : N := num s2
 [p 34462179 21 0 1354 l2].
Local Definition w24 : N := num s2
 [p 34462179 22 0 1346 l2].
Local Definition w25 : N := num s2
 [p 34462179 23 0 1338 l2].
Local Definition w26 : N := num s2
 [p 34462179 24 0 1330 l2].
Local Definition w27 : N := num s2
 [p 34462179 25 0 1322 l2].
Local Definition w28 : N := num s2
 [p 34462179 26 0 1314 l2].
Local Definition w29 : N := num s2
 [p 34462179 27 0 1306 l2].
Local Definition w30 : N := num s2
 [p 34462179 28 0 1298 l2].
Local Definition w31 : N := num s2
 [p 34462179 29 0 1290 l2].
Local Definition w32 : N := num s2
 [p 34462179 30 0 1282 l2].
Local Definition w33 : N := num s2
 [p 34462179 31 0 1274 l2].
Local Definition w34 : N := num s2
 [p 34462179 32 0 1266 l2].
Local Definition w35 : N := num s2
 [p 34462179 33 0 1258 l2].
Local Definition w36 : N := num s2
 [p 34462179 34 0 1250 l2].
Local Definition w37 : N := num s2
 [p 34462179 35 0 1242 l2].
Local Definition w38 : N := num s2
 [p 34462179 36 0 1234 l2].
Local Definition w39 : N := num s2
 [p 34462179 37 0 1226 l2].
Local Definition w40 : N := num s2
 [p 34462179 38 0 1218 l2].
Local Definition w41 : N := num s2
 [p 34462179 39 0 1210 l2].
Local Definition w42 : N := num s2
 [p 34462179 40 0 1202 l2].
Local Definition w43 : N := num s2
 [p 34462179 41 0 1194 l2].
Local Definition w44 : N := num s2
 [p 34462179 42 0 1186 l2].
Local Definition w45 : N := num s2
 [p 34462179 43 0 1178 l2].
Local Definition w46 : N := num s2
 [p 34462179 44 0 1170 l2].
Local Definition w47 : N := num s2
 [p 34462179 45 0 1162 l2].
Local Definition w48 : N := num s2
 [p 34462179 46 0 1154 l2].
Local Definition w49 : N := num s2
 [p 34462179 47 0 1146 l2].
Local Definition w50 : N := num s2
 [p 34462179 48 0 1138 l2].
Local Definition w51 : N := num s2
 [p 34462179 49 0 1130 l2].
Local Definition w52 : N := num s2
 [p 34462179 50 0 1122 l2].
Local Definition w53 : N := num s2
 [p 34462179 51 0 1114 l2].
Local Definition w54 : N := num s2
 [p 34462179 52 0 1106 l2].
Local Definition w55 : N := num s2
 [p 34462179 53 0 1098 l2].
Local Definition w56 : N := num s2
 [p 34462179 54 0 1090 l2].
Local Definition w57 : N := num s2
 [p 34462179 55 0 1082 l2].
Local Definition w58 : N := num s2
 [p 34462179 56 0 1074 l2].
Local Definition w59 : N := num s2
 [p 34462179 57 0 1066 l2].
Local Definition w60 : N := num s2
 [p 34462179 58 0 1058 l2].
Local Definition w61 : N := num s2
 [p 34462179 59 0 1050 l2].
Local Definition w62 : N := num s2
 [p 34462179 60 0 1042 l2].
Local Definition w63 : N := num s2
 [p 34462179 61 0 1034 l2].
Local Definition w64 : N := num s2
 [p 34462179 62 0 1026 l2].
Local Definition w65 : N := num s2
 [p 34462179 63 0 1018 l2].
Local Definition w66 : N := num s2
 [p 34462179 64 0 1010 l2].
Local Definition w67 : N := num s2
 [p 34462179 65 0 1002 l2].
Local Definition w68 : N := num s2
 [p 34462179 66 0 994 l2].
Local Definition w69 : N := num s2
 [p 34462179 67 0 986 l2].
Local Definition w70 : N := num s2
 [p 34462179 68 0 978 l2].
Local Definition w71 : N := num s2
 [p 34462179 69 0 970 l2].
Local Definition w72 : N := num s2
 [p 34462179 70 0 962 l2].
Local Definition w73 : N := num s2
 [p 34462179 71 0 954 l2].
Local Definition w74 : N := num s2
 [p 34462179 72 0 946 l2].
Local Definition w75 : N := num s2
 [p 34462179 73 0 938 l2].
Local Definition w76 : N := num s2
 [p 34462179 74 0 930 l2].
Local Definition w77 : N := num s2
 [p 34462179 75 0 922 l2].
Local Definition w78 : N := num s2
 [p 34462179 76 0 914 l2].
Local Definition w79 : N := num s2
 [p 34462179 77 0 906 l2].
Local Definition w80 : N := num s2
 [p 34462179 78 0 898 l2].
Local Definition w81 : N := num s2
 [p 34462179 79 0 890 l2].
Local Definition w82 : N := num s2
 [p 34462179 80 0 882 l2].
Local Definition w83 : N := num s2
 [p 34462179 81 0 874 l2].
Local Definition w84 : N := num s2
 [p 34462179 82 0 866 l2].
Local Definition w85 : N := num s2
 [p 34462179 83 0 858 l2].
Local Definition w86 : N := num s2
 [p 34462179 84 0 850 l2].
Local Definition w87 : N := num s2
 [p 34462179 85 0 842 l2].
Local Definition w88 : N := num s2
 [p 34462179 86 0 834 l2].
Local Definition w89 : N := num s2
 [p 34462179 87 0 826 l2].
Local Definition w90 : N := num s2
 [p 34462179 88 0 818 l2].
Local Definition w91 : N := num s2
 [p 34462179 89 0 810 l2].
Local Definition w92 : N := num s2
 [p 34462179 90 0 802 l2].
Local Definition w93 : N := num s2
 [p 34462179 91 0 794 l2].
Local Definition w94 : N := num s2
 [p 34462179 92 0 786 l2].
Local Definition w95 : N := num s2
 [p 34462179 93 0 778 l2].
Local Definition w96 : N := num [(-81899) @ 0; (-15) @ 1962; (-327967) @ 7845; (-15) @ 9809; 1 @ 15692]
 [p (-11487393) 94 0 770 [(1, 5, 1961); (1, -15, 3923); (1, 1, 7847)]].
Local Definition w97 : N := num [(-1172807) @ 0; (-75) @ 1963; (-15) @ 7846; (-204935) @ 15692; (-75) @ 17653; (-15) @ 23536; 11 @ 31381]
 [p (-11774577825) 92 0 754 [(1, 5, 1961); (1, -15, 3923); (1, -255, 7847); (261377, 1, 15691)]].
Local Definition w98 : N := num s1
 [p 0x20cd3170cfbce3 90 0 738 l1].
Local Definition w99 : N := num s1
 [p 0x20cd3170cfbce3 88 1 722 l1].
Local Definition w100 : N := num s1
 [p 0x20cd3170cfbce3 86 2 706 l1].
Local Definition w101 : N := num s1
 [p 0x20cd3170cfbce3 84 3 690 l1].
Local Definition w102 : N := num s1
 [p 0x20cd3170cfbce3 82 4 674 l1].
Local Definition w103 : N := num s1
 [p 0x20cd3170cfbce3 80 5 658 l1].
Local Definition w104 : N := num s1
 [p 0x20cd3170cfbce3 78 6 642 l1].
Local Definition w105 : N := num s1
 [p 0x20cd3170cfbce3 76 7 626 l1].
Local Definition w106 : N := num s1
 [p 0x20cd3170cfbce3 74 8 610 l1].
Local Definition w107 : N := num s1
 [p 0x20cd3170cfbce3 72 9 594 l1].
Local Definition w108 : N := num s1
 [p 0x20cd3170cfbce3 70 10 578 l1].
Local Definition w109 : N := num s1
 [p 0x20cd3170cfbce3 68 11 562 l1].
Local Definition w110 : N := num s1
 [p 0x20cd3170cfbce3 66 12 546 l1].
Local Definition w111 : N := num s1
 [p 0x20cd3170cfbce3 64 13 530 l1].
Local Definition w112 : N := num s1
 [p 0x20cd3170cfbce3 62 14 514 l1].
Local Definition w113 : N := num s1
 [p 0x20cd3170cfbce3 60 15 498 l1].
Local Definition w114 : N := num s1
 [p 0x20cd3170cfbce3 58 16 482 l1].
Local Definition w115 : N := num s1
 [p 0x20cd3170cfbce3 56 17 466 l1].
Local Definition w116 : N := num s1
 [p 0x20cd3170cfbce3 54 18 450 l1].
Local Definition w117 : N := num s1
 [p 0x20cd3170cfbce3 52 19 434 l1].
Local Definition w118 : N := num s1
 [p 0x20cd3170cfbce3 50 20 418 l1].
Local Definition w119 : N := num s1
 [p 0x20cd3170cfbce3 48 21 402 l1].
Local Definition w120 : N := num [(-4918963) @ 0; (-225) @ 1964; (-45) @ 7847; (-1639715) @ 31382; (-75) @ 33346; (-15) @ 39229; (-2049589) @ 62764; (-375) @ 64726; (-75) @ 70609; (-15) @ 94144; 11 @ 125525]
 [p (-0xaef107aefe9a1) 44 21 370 [(1, 5, 1961); (1, -15, 3923); (1, -255, 7847); (1, -261375, 15691); (0x3f40d794153e8090001, 1, 31383)]; p (-0x2b7ac022c3ca970f593e9a1) 44 21 63133 [(1, 5, 1961); (1, -15,
 3923); (1, -255, 7847); (1, -261375, 15691); (1, -68317413375, 31383)]].
Local Definition w121 : N := num s0
 [p 0x203aa9c17c689784ade2cf68053f187a61cccabce3 40 19 338 l0].
Local Definition w122 : N := num s0
 [p 0x7ded09b101aac1d6d14d3bede3eb472b6f0da708adf0a92b11b68a2af10d0427987da86999fc957 36 17 306 l0].
Local Definition w123 : N := num s0
 [p 0x1ec04bce01cbcc52facd647bc0c441a62dcc63b7d47ed6767c264541313d21c90ef9e37c8a88b3fa5a0ab73f88da02e2aa171eef493683320a3fb 32 15 274 l0].
Local Definition w124 : N := num s0
 [p 0x7826ae1ff56265564be3bea351173542bba5acbe1ef32e36dbbf65ed992cdad883248f1041922e852446945c8a8f74fecc2fa8f14bc5d5df5fe3a4214e75d3ec9efdda636e207ddcd3669e140f 28 13 242 l0].
Local Definition w125 : N := num [(-8198381) @ 0; (-375) @ 1964; (-75) @ 7847; (-15) @ 31382; (-32793895) @ 125525; (-375) @ 127491; (-75) @ 133374; (-15) @ 156909; 1 @ 251052]
 [p (-0x9c7c29d592dbb3dd2be08965978f3d313988d4ee068978b62e7f56b460e812d1b78562acc2253029dbded77f6645ff0be8d3a321fb5a313954b0612862f6d19cb702ed7f3a47cbf0f2a98d7c2d3caf81160a3093f59d65df2268c209961ebf1)
 24 11 210 [(1, 5, 1961); (1, -15, 3923); (1, -255, 7847); (1, -261375, 15691); (1, -68317413375, 31383); (1, -0x3f40d79411447e4ffff, 62763); (1, 1, 125527)]].
Local Definition w126 : N := num [(-87633227) @ 0; (-1875) @ 1965; (-375) @ 7848; (-75) @ 31383; (-15) @ 125526; (-5124035) @ 251054; (-1875) @ 253015; (-375) @ 258898; (-75) @ 282433; (-15) @ 376576;
 11 @ 502101]
 [p (-0x280ce4b551cb771cc3f694e11b07bc6b93e1e6cf65f78f8def9c0c35a61943addbda08d673800be19df6bbccb3f5406f5c35f98fec36fd80844b68e154173cb65fe781a311f41ab8d1666036a9) 16 7 146 [(1, 5, 1961); (1, -15, 3923);
 (1, -255, 7847); (1, -261375, 15691); (1, -68317413375, 31383); (1, -0x3f40d79411447e4ffff, 62763); (1, -0xfa0fa876012630f8c869799f8d2d8ffffffff, 125527); (0x3d10a57ee9bb7481b5049f17e585e80a29155b1fbb68abce05121bd5bfd3215877500000001,
 1, 251051)]].
Local Definition g22 : Z := Z.of_N d_gd + law [(-15) @ 2]
 [].
Local Definition g63 : Z := g22 + law [37 @ 2; (-13065) @ 3925; (-466005) @ 5884; 5696551 @ 7842; 14446605 @ 9804; (-8821933679) @ 11761; (-11079621675) @ 13724; 708595187459 @ 15681; 3459732495 @ 17652;
 (-1) @ 19617]
 [].
Local Definition g70 : Z := g63 + law [(-15) @ 3]
 [].
Local Definition g129 : Z := g70 + law [(-847) @ 0; (-2952327067) @ 19618; (-29523066045) @ 21578; 44284599045 @ 23541; 221422995225 @ 25502; 96363233746041 @ 27458; 240908077601235 @ 29420; (-0x522a096a2bf991)
 @ 31377; (-0x66b48bc19a63d5) @ 33340; 0x2bdd1c252d73b0fd @ 35297; 0x36d4632e5cac87 @ 37268; (-0x523e95faddfffd) @ 39231; (-883093336875) @ 41209; (-0x2bb13fad45effff1) @ 43152; (-15012586726875) @ 45133;
 45037760180625 @ 47095; 225188800903125 @ 49056; (-1) @ 51001]
 [].
Local Definition g135 : Z := g129 + law [(-105) @ 0]
 [].
Local Definition g247 : Z := g135 + law [37 @ 1; 0x15de20f5e1333a1e8d @ 50998; 0x6d56a4cd6600003d53 @ 52959; (-0xa401f7341900005b05) @ 54922; (-0x33409d4047d0001c719) @ 56883; (-0x57210b53ad47fffd11b89)
 @ 58839; (-0xd9d29c513133fff2391d3) @ 60801; 0x51aefa9e72737fdf22bf991 @ 62758; 0x661ab9460f105fd6b9a63d5 @ 64721; (-0x2b9b69cb4119a8f5b1d73b0fd) @ 66678; (-0x3682443e116013331c8ac87) @ 68649; 0x1470d9974684072200e20c9
 @ 70614; 0x66343ff4609423aa049c343 @ 72575; 0x2b6fce6175d88f6b9f22b6091 @ 74533; 0x6c9783f3a69d668d0dd6c719 @ 76499; (-0x5171a2f6bcf60c6b7bafaee387) @ 78455; (-0xcb9c1768d8671f0cb5379c6e2d) @ 80417; (-0xadeb008b0c6e9870d3096d4c9c51)
 @ 82374; (-0xd965c0adcf8a3e8d07cbc19a7695) @ 84337; 0x518628412dd3d77a3c54252d73b0fd @ 86294; 0x65e7b2517948cd58cb692e5cac87 @ 88265; 0x569e8ac540b114aeb58601487fffd @ 90226; 0x362316bb486eaced3173c0cd5
 @ 92206; (-0x5134a218eca603a2c2187545effff1) @ 94149; (-0x196072a7c9f3e122dca7a4a5db) @ 96130; 0x56b43267f20141316c287d5191 @ 98092; 0x1b184fc07ba0645f71cca7297d5 @ 100053; (-0x28a477a0b970967bf74e7f1900000003)
 @ 101996; (-1) @ 113763]
 [p (-0x28e1b32e8a7619c0291) 2 0 103989 [(5, 17, 1963)]; p (-0xd92f07e73f9368ccda25) 2 0 107913 [(1, -3, 1962)]; p 0xcb9c1768cb9a32400c82b 2 0 111836 []].
Local Definition g464 : Z := g247 + law [(-135) @ 1]
 [].
Local Definition g516 : Z := Z.of_N d_gd + Z.shiftl g464 126169 + law [(-0xa8e3ae1bcc91908eaeb39878e4fd9af9630bc968f7bedfdbc75d2666666666666672fe64f) @ 0; (-17949) @ 1962; 2559 @ 3927; 15 @ 5884; 81869
 @ 7847; 15 @ 9809; 102467 @ 15693; 75 @ 17653; 15 @ 23536; (-61) @ 31381; (-477) @ 126169; (-0xace681de6ee1d53adcf135b2666666b2c9d3) @ 239931; (-0x1b04044ac15349513285b063e000000004041) @ 241893; 0x2886067021fcedf9cbc88895d000000005b05
 @ 243856; 0xca9e2030a9f0a5e0faeaaaed100000001c719 @ 245817; 0x1587336b920e5e6cb442888f967fffffffd116d9 @ 247773; 0x35d2008ced23ec0fc2a65566f83fffffff2391d3 @ 249735; (-0x142ec034d8ed7885e8fe60069d17fffffdf22bf991)
 @ 251692; 1 @ 252342; (-0x193a70420f28d6a7633df808445dfffffd6b9a63d5) @ 253655; 0xac64a9c3679710227b7cc98dd32cfffff5b1d73b0fd @ 255612; 0xd77dd434417cd42b1a5bfbf147f83ffff31c8ac87 @ 257583; (-0x50cf2f93988ecf9029e27e7a7afd17ffea00e20c9)
 @ 259548; (-0x1940bede1faca0dd0d16c786466f177ff92049c343) @ 261509; (-0xabb84519a42f791259014cc44559d300149f22b6091) @ 263467; (-0x1ad4cacc01a76aeadde833feaad608f80338dd6c719) @ 265433; 0x141f9819013d9030266e26ff002086b9fa85bafaee387
 @ 267389; 0x324efc3e8319e8786013617d805150d0f24e5379c6e2d @ 269351; 0x2af8e2574fde8e2f096a32b576cc84c2d522a096d4c9b61 @ 271308; 0x35b71aed23d631bacbc4bf62d47fa5f38a6b48bc19a7695 @ 273271; (-0x1424aa18ed7052a60c69c7c50fafde3b543dd1c252d73b0fd)
 @ 275228; (-0x192dd49f28cc674f8f8439b6539bd5ca294d4632e5cac87) @ 277199; (-0x1566f4ba7c4757d06d30644160aadc1f054f05a81487fffd) @ 279160; (-0xd6058f48dac96e2443e3ea8dc6ac993635163890cd5) @ 281140; 0x1410856ed482e253665d5dfd4aa02e5d18e993fad45effff1
 @ 283083; 0x64529b2a268e6ba0ffd2d5f27520e7d17c8fe3e625db @ 285064; (-0x156c4e77aae669a6614bb05a710306d610e908bb27191) @ 287026; (-0x6b1d88565680103fe67a71c4350f222e548d2ba7c37d5) @ 288987; 0x141589903038030bfb36f554c9f2d668ac162990a1eccc5e17b
 @ 290929; 0x646bafd0f1180f3be812caa7f1be300b5c6ecfd3299ffffc2ad @ 292890; 0x1556e229333b833cbaea64aa169203cf38ef4e51341900005b05 @ 294853; 0x6ab26ace0029902fa693f75270da130c1cac8796047d0001c719 @ 296814;
 (-0x5005d01a801f2c23bceef97dd4a38e490da84d9c452b80002ee477) @ 298770; (-0xc80e8842404dee5958556fba9398e3b6a224c206acecc000dc6e2d) @ 300732; 0x55710a5f99c781a0a02c05dbbe8c1b3313869e7c2f58c80215a593af @
 302689; 0x6acd4cf780396208c8370752ae2f21ffd868461b3b2efa029465cb0b @ 304652; (-0x280cfcdcd01584c34b14a2bf0151acbff0d20405267a6570a4e28c4f03) @ 306609; (-0x32103c14041ae5f41dd9cb6ec1a617efed0685067018feccce375379)
 @ 308580; (-0x551b99553a2dba1eff8bd9d5e2cd8f17e81707cad93a00e4401c418d5) @ 310540; (-0xd4c4ff551172514d7edda096b701e5bbc439937b1f11023aa049c343) @ 312506; 0x27e4efdff3456f3e87c98e1c42505b1330e132012153eb09460dd49f6f
 @ 314464; 0x63bc57afe02d961c5377e346a5c8e3affa32fd02d351cb972f22938e7 @ 316430; (-0x5530e03b8f7c458d874bbccc5846427ba66b34a3aa96399948450511c79) @ 318386; (-0xd4fa3094e6b6ade1d23d57fedcafa635200c03992a778fff34ac86391d3)
 @ 320348; 0x4fddd237d6848134aed700ff92c1de53fba8d9ee95c62a410d3096d4c9c51 @ 322305; 0x63d546c5cc25a181da8cc13f777255e8fa93106a3b37b4d1507cbc19a7695 @ 324268; 0x54dbaf5b53ecc947f9c4710f8bedfc392abe6a003071f74dfc3abdad28c4f03
 @ 326225; 0x6a129b3228e7fb99f8358d536ee97b47756e04803c8e75217b496d1a35379 @ 328196; (-0x27c6fa32cf56fe59bd1414ff49978e3ad3d6988a539832078e58601487fffd) @ 330157; (-0x18dc5c5fc1965ef8162c8d1f8dfeb8e4c4661f56743f1f44b8f73c0cd5)
 @ 332137; (-0xa9e221bf35bf1870dd134ba35c6e47b6b49a9badf9fe6716e4ecf157420001d1) @ 334075; (-0x1a8b5545e065dbd1a28b03d186713b348c3828532f0fc01b93c505b5a25) @ 336061; 0x4fa1ffd1a1319374e7a10b749353b19da3ff4b5283ece6762debf82ae6f
 @ 338023; 0x18e29ff1825f7e14886253946e0a2781433fc789c93a0804ee59bd8d682b @ 339984; 0x549c1fcebb44acac361b1c2bdc88ecb7868b7eda9ed4d399986e4ff1900000003 @ 341927; 3 @ 353692; 1 @ 365458]
 [p (-225243) 8 3 2043 [(1, -3, 1962)]; p 675729 8 3 5966 [(5, 17, 1963)]; p 57436965 8 3 9890 [(1, -3, 1962)]; p (-287184825) 8 3 13813 [(3, -41, 1960)]; p 58872889125 8 3 17734 [(1, -3, 1962)]; p (-176618667375)
 8 3 21657 [(5, 17, 1963)]; p (-15012586726875) 8 3 25581 [(1, -3, 1962)]; p 225188800903125 8 3 29504 []; p 0x28e1b32e8a7619c0291 2 0 343920 [(0xa68b781b4f45a4920b993f8ac362048005, -0xf9d13428f6e876db1165df50251306bfef,
 1963)]; p (-0xd92f07e73f9368ccda25) 2 0 347844 [(0xeb1f40268e07f764c51495f113d5abfff, -0x323557083ba9b37eda15baaf7ae6f60ffd, 1962)]; p 0xd4fa3094d952fcd707377681d2d35bd186b30a01815e7933f0c7d5 2 0 351767
 []; p (-0xa19e5f2726f48138251713ef9b0f12118fd6f) 4 1 353741 [(1, 5, 1961); (1, 17, 3924)]; p 0xa0fcc0c7ffcd8cb6ecf1fcdbab7402ff7e47191 4 1 361588 [(1, 5, 1961)]].
Local Definition g670 : Z := g516 + law [(-31) @ 2; 819855 @ 31383; 75 @ 33346; 15 @ 39229; (-7) @ 62763]
 [p 0xaef107aefe9a1 8 3 31465 l1].
Local Definition g880 : Z := g670 + law [1 @ 5; 4099185 @ 62763; 375 @ 64726; 75 @ 70609; 15 @ 94144; (-1) @ 125529]
 [p 0x2b7ac022c3ca970f593e9a1 8 3 62845 [(1, 5, 1961); (1, -15, 3923); (1, -255, 7847); (1, -261375, 15691); (1, -68317413375, 31383)]].
Local Definition g1329 : Z := g880 - Z.shiftl g880 365456 + law [(-49190577) @ 0; (-1125) @ 1965; (-225) @ 7848; (-45) @ 31383; (-5) @ 125526; (-287) @ 365454; (-8198475) @ 490983; (-375) @ 492947; (-75)
 @ 498830; (-15) @ 522365; (-20496139) @ 616508; (-1875) @ 618471; (-375) @ 624354; (-75) @ 647889; (-0x2000000000000) @ 730862; (-15) @ 742032; 11 @ 867557]
 [p (-0xabe3895d422dd2c39f64522ac6a5d7e209998e9a1) 8 3 82 [(1, 5, 1961); (1, -15, 3923); (1, -255, 7847); (1, -261375, 15691); (1, -68317413375, 31383); (1, -0x3f40d79411447e4ffff, 62763); (0x3d10a57ee9bb7481b5049f17e585e80a29155f07fa0a83d29dd5fef765b99f8d2d900000001,
 1, 490983)]; p (-0x29f9ade5ab38eb479b19bea4a14e6d0e7a59e507c82058171287e7368c4d01d274dec049998e9a1) 8 3 616589 [(1, 5, 1961); (1, -15, 3923); (1, -255, 7847); (1, -261375, 15691); (1, -68317413375, 31383);
 (1, -0x3f40d79411447e4ffff, 62763); (1, -0xfa0fa876012630f8c869799f8d2d8ffffffff, 125527)]].
Local Definition g1740 : Z := g1329 + law [(-2402659) @ 4; (-375) @ 1966; (-75) @ 7849; (-15) @ 31384; 4099235 @ 125528; 375 @ 127491; 75 @ 133374; 15 @ 156909; (-1) @ 251052]
 [p (-0x29f9ade5ab38eb479b19bea4a14e6d0e7a59e25839fae30e5b3cd8b8fb0456b7dd7f3823335431d) 16 7 148 [(1, 5, 1961); (1, -15, 3923); (1, -255, 7847); (1, -261375, 15691); (1, -68317413375, 31383); (1, -0x3f40d79411447e4ffff,
 62763); (1, -0x3e83ea1d80498c3e321a5e67e34b63fffffffd, 125525)]].
Local Definition g2152 : Z := g1740 + law [353037 @ 4; 5124035 @ 251054; 1875 @ 253015; 375 @ 258898; 75 @ 282433; 15 @ 376576; (-1) @ 502105]
 [p 0x280ce4b551cb771cc3f694e11b07bc6b93e1e6cf65f78f8def9c0c35a61943addbda08d673800be19df6bbccb3f5406f5c35f98fec36fd80844b68e154173cb65fe781a311f41ab8d1666036a9 16 7 251197 [(1, 5, 1961); (1, -15, 3923);
 (1, -255, 7847); (1, -261375, 15691); (1, -68317413375, 31383); (1, -0x3f40d79411447e4ffff, 62763); (1, -0xfa0fa876012630f8c869799f8d2d8ffffffff, 125527)]].
Local Definition w127 : N := Z.to_N g2152.
Local Definition w128 : N := num [(-15) @ 1; 15 @ 867555]
 [].
Local Open Scope N_scope.
Definition half : lscfg := (((C, reps [] ++ startEnd 102, S1, reps [times 1 [a w0; b 7];
 times 1954 [a 1; b 6];
 times 3 [a 1; b 3];
 times 1 [a 1; b 12; a 1; b 6; a 1; b 12; a w1; b 6; a w2; b 6; a w3; b 6; a w4; b 6; a w5; b 6; a w6; b 6; a w7; b 6; a w8; b 6; a w9; b 6; a w10; b 6; a w11; b 6; a w12; b 6; a w13; b 6; a w14; b 6;
 a w15; b 6; a w16; b 6; a w17; b 6; a w18; b 6; a w19; b 6; a w20; b 6; a w21; b 6; a w22; b 6; a w23; b 6; a w24; b 6; a w25; b 6; a w26; b 6; a w27; b 6; a w28; b 6; a w29; b 6; a w30; b 6; a w31; b
 6; a w32; b 6; a w33; b 6; a w34; b 6; a w35; b 6; a w36; b 6; a w37; b 6; a w38; b 6; a w39; b 6; a w40; b 6; a w41; b 6; a w42; b 6; a w43; b 6; a w44; b 6; a w45; b 6; a w46; b 6; a w47; b 6; a w48;
 b 6; a w49; b 6; a w50; b 6; a w51; b 6; a w52; b 6; a w53; b 6; a w54; b 6; a w55; b 6; a w56; b 6; a w57; b 6; a w58; b 6; a w59; b 6; a w60; b 6; a w61; b 6; a w62; b 6; a w63; b 6; a w64; b 6; a w65;
 b 6; a w66; b 6; a w67; b 6; a w68; b 6; a w69; b 6; a w70; b 6; a w71; b 6; a w72; b 6; a w73; b 6; a w74; b 6; a w75; b 6; a w76; b 6; a w77; b 6; a w78; b 6; a w79; b 6; a w80; b 6; a w81; b 6; a w82;
 b 6; a w83; b 6; a w84; b 6; a w85; b 6; a w86; b 6; a w87; b 6; a w88; b 6; a w89; b 6; a w90; b 6; a w91; b 6; a w92; b 6; a w93; b 6; a w94; b 6; a w95; b 6; a w96; b 7];
 times 7837 [a 1; b 6];
 times 3 [a 1; b 3];
 times 2 [a 1; b 12; a 1; b 6];
 times 1 [a w97; b 6; a w98; b 6; a w99; b 6; a w100; b 6; a w101; b 6; a w102; b 6; a w103; b 6; a w104; b 6; a w105; b 6; a w106; b 6; a w107; b 6; a w108; b 6; a w109; b 6; a w110; b 6; a w111; b 6;
 a w112; b 6; a w113; b 6; a w114; b 6; a w115; b 6; a w116; b 6; a w117; b 6; a w118; b 6; a w119; b 6; a w120; b 6; a w121; b 6; a w122; b 6; a w123; b 6; a w124; b 6; a w125; b 7];
 times 125515 [a 1; b 6];
 times 3 [a 1; b 3];
 times 2 [a 1; b 12; a 1; b 6];
 times 1 [a 1; b 6; a 1; b 6; a w126; b 6]]), reps [times 1 [TReg 251048 251048; TRun (a 6); TRun (b 12); TRun (a 1); TRun (b 2); TRun (a w127); TRun (b 6); TRun (a w128); TRun (b 6); TReg 433775 433773;
 TRun (a 126); TRun (b 6); TRun (a 30); TRun (b 6); TRun (a 6); TRun (b 12); TRun (a 1); TRun (b 2)]]), []).
