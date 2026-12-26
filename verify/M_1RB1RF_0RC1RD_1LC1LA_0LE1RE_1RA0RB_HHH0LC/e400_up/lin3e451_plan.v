From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e92_inv lin3e83_law lin3e108_l1s.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e134_fast lin3e134_inst.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition six_plan := map fst (endW 6 25 434).
(* six_plan written out; six_ok is the one evaluation of endW 6 *)
Definition six_lit : list (nat * option nat) := map (fun x : N * option N => (N.to_nat (fst x), option_map N.to_nat (snd x))) [
  (1739, None); (1735, None); (1731, None); (1727, None); (1723, None); (1719, None); (1715, None); (1711, None); (1707, None); (1703, None); (1699,
  None); (1695, None); (1691, None); (1687, None); (1683, None); (1679, None); (1675, None); (1671, None); (1667, None); (1663, None); (1659, None);
  (1655, None); (1651, None); (1647, None); (1643, None); (1639, None); (1635, None); (1631, None); (1627, None); (1623, None); (1619, None); (1615,
  None); (1611, None); (1607, None); (1603, None); (1599, None); (1594, Some 62799); (1590, Some 62799); (1586, Some 62799); (1582, Some 62799); (1578,
  Some 62799); (1574, Some 62799); (1570, Some 62799); (1566, Some 62799); (1562, Some 62799); (1558, Some 62799); (1554, Some 62799); (1550, Some
  62799); (1546, Some 62799); (1542, Some 62799); (1538, Some 62799); (1534, Some 62799); (1530, Some 62799); (1526, Some 62799); (1522, Some 62799);
  (1518, Some 62798); (1514, Some 62798); (1510, Some 62798); (1506, Some 62798); (1502, Some 62797); (1498, None); (1494, None); (1490, None); (1486,
  None); (1482, None); (1478, None); (1474, None); (1470, None); (1466, None); (1462, None); (1458, None); (1454, None); (1450, None); (1446, None);
  (1442, None); (1438, None); (1434, None); (1430, None); (1426, None); (1422, None); (1418, None); (1414, None); (1410, None); (1406, None); (1402,
  None); (1398, None); (1394, None); (1390, None); (1386, None); (1382, None); (1378, None); (1374, None); (1370, None); (1366, None); (1362, None);
  (1358, None); (1354, None); (1350, None); (1346, None); (1342, None); (1338, None); (1334, None); (1330, None); (1326, None); (1322, None); (1318,
  None); (1314, None); (1310, None); (1306, None); (1302, None); (1298, None); (1294, None); (1290, None); (1286, None); (1282, None); (1278, None);
  (1274, None); (1270, None); (1266, None); (1262, None); (1258, None); (1254, None); (1250, None); (1246, None); (1242, None); (1238, None); (1234,
  None); (1230, None); (1226, None); (1222, None); (1218, None); (1214, None); (1210, None); (1206, None); (1202, None); (1198, None); (1194, None);
  (1190, None); (1186, None); (1182, None); (1178, None); (1174, None); (1170, None); (1166, None); (1162, None); (1158, None); (1154, None); (1150,
  None); (1146, None); (1142, None); (1138, None); (1134, None); (1130, None); (1126, None); (1121, Some 62799); (1117, Some 62799); (1113, Some 62799);
  (1109, Some 62799); (1105, Some 62799); (1101, Some 62799); (1097, Some 62799); (1093, Some 62799); (1089, Some 62799); (1085, Some 62799); (1081,
  Some 62799); (1077, Some 62799); (1073, Some 62799); (1069, Some 62799); (1065, Some 62799); (1061, Some 62799); (1057, Some 62799); (1053, Some
  62799); (1049, Some 62799); (1045, Some 62798); (1041, Some 62798); (1037, Some 62798); (1033, Some 62798); (1029, Some 62797); (1025, None); (1021,
  None); (1017, None); (1013, None); (1009, None); (1005, None); (1001, None); (997, None); (993, None); (989, None); (985, None); (981, None); (977,
  None); (973, None); (969, None); (965, None); (961, None); (957, None); (953, None); (949, None); (945, None); (941, None); (937, None); (933, None);
  (929, None); (925, None); (921, None); (917, None); (913, None); (909, None); (905, None); (901, None); (897, None); (893, None); (889, None); (885,
  None); (881, None); (877, None); (873, None); (869, None); (865, None); (861, None); (857, None); (853, None); (849, None); (845, None); (841, None);
  (837, None); (833, None); (829, None); (825, None); (821, None); (817, None); (813, None); (809, None); (805, None); (801, None); (797, None); (793,
  None); (789, None); (785, None); (781, None); (777, None); (773, None); (769, None); (765, None); (761, None); (757, None); (753, None); (749, None);
  (745, None); (741, None); (737, None); (733, None); (729, None); (725, None); (721, None); (717, None); (713, None); (709, None); (705, None); (701,
  None); (697, None); (693, None); (689, None); (685, None); (681, None); (677, None); (673, None); (669, None); (665, None); (661, None); (657, None);
  (653, None); (648, Some 62799); (644, Some 62799); (640, Some 62799); (636, Some 62799); (632, Some 62799); (628, Some 62799); (624, Some 62799);
  (620, Some 62799); (616, Some 62799); (612, Some 62799); (608, Some 62799); (604, Some 62799); (600, Some 62799); (596, Some 62799); (592, Some
  62799); (588, Some 62799); (584, Some 62799); (580, Some 62799); (576, Some 62799); (572, Some 62798); (568, Some 62798); (564, Some 62798); (560,
  Some 62798); (556, Some 62797); (552, None); (548, None); (544, None); (540, None); (536, None); (532, None); (528, None); (524, None); (520, None);
  (516, None); (512, None); (508, None); (504, None); (500, None); (496, None); (492, None); (488, None); (484, None); (480, None); (476, None); (472,
  None); (468, None); (464, None); (460, None); (456, None); (452, None); (448, None); (444, None); (440, None); (436, None); (432, None); (428, None);
  (424, None); (420, None); (416, None); (412, None); (408, None); (404, None); (400, None); (396, None); (392, None); (388, None); (384, None); (380,
  None); (376, None); (372, None); (368, None); (364, None); (360, None); (356, None); (352, None); (348, None); (344, None); (340, None); (336, None);
  (332, None); (328, None); (324, None); (320, None); (316, None); (312, None); (308, None); (304, None); (300, None); (296, None); (292, None); (288,
  None); (284, None); (280, None); (276, None); (272, None); (268, None); (264, None); (260, None); (256, None); (252, None); (248, None); (244, None);
  (240, None); (236, None); (232, None); (228, None); (224, None); (220, None); (216, None); (212, None); (208, None); (204, None); (200, None); (196,
  None); (192, None); (188, None); (184, None); (180, None); (175, Some 62799); (171, Some 62799); (167, Some 62799); (163, Some 62799); (159, Some
  62799); (155, Some 62799); (151, Some 62799); (147, Some 62799); (143, Some 62799); (139, Some 62799); (135, Some 62799); (131, Some 62799); (127,
  Some 62799); (123, Some 62799); (119, Some 62799); (115, Some 62799); (111, Some 62799); (107, Some 62799); (103, Some 62799); (99, Some 62798); (95,
  Some 62798); (91, Some 62798); (87, Some 62798); (83, Some 62797); (79, None); (75, None); (71, None); (67, None); (63, None); (59, None); (55, None);
  (51, None); (47, None); (43, None); (39, None); (35, None); (31, None); (27, None); (23, None); (19, None); (15, None); (11, None); (7, None); (3,
  None)]%N.
Fixpoint plan_eqb (a b : list (nat * option nat)) : bool :=
  match a, b with
  | [], [] => true
  | (m, x) :: a', (n, y) :: b' => (Nat.eqb m n && match x, y with None, None => true | Some i, Some j => Nat.eqb i j | _, _ => false end && plan_eqb a' b')%bool
  | _, _ => false
  end.
Lemma plan_eqb_ok a : forall b, plan_eqb a b = true -> a = b.
Proof.
  induction a as [|[m x] a IH]; intros [|[n y] b] H; try discriminate; [reflexivity|]. cbn [plan_eqb] in H.
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2]. apply Nat.eqb_eq in H1. rewrite (IH _ H3), H1.
  destruct x as [i|], y as [j|]; try discriminate; [apply Nat.eqb_eq in H2; rewrite H2|]; reflexivity.
Qed.
Lemma six_ok : (let e := endW 6 25 434 in
  (chkW (cqK 6) (2*pK 6+2) (2*Z.of_nat 6+25+8*Z.of_nat 434) 1742 e && plan_eqb (map fst e) six_lit)%bool) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma six_plan_lit : six_plan = six_lit.
Proof. exact (plan_eqb_ok _ _ (proj2 (andb_prop _ _ six_ok))). Qed.
Lemma six_length : length six_plan=434%nat /\ trlN 1742 six_plan=4%nat.
Proof. rewrite six_plan_lit. vm_compute. split;reflexivity. Qed.
Lemma six_x : 2*Z.of_nat 6+25+8*Z.of_nat 434=pK 6+6-4*Z.of_nat 6974.
Proof. vm_compute. reflexivity. Qed.
Lemma six_chk :
 chkW (cqK 6) (2*pK 6+2) (2*Z.of_nat 6+25+8*Z.of_nat 434) 1742 (endW 6 25 434)=true.
Proof. exact (proj1 (andb_prop _ _ six_ok)). Qed.
Lemma six_exp : expOK 6974 (1742+1).
Proof. unfold expOK. vm_compute. discriminate. Qed.
Theorem six_trl Gx : (L6K 6<=Gx)%N -> trlOK 6 6974 1742 Gx six_plan.
Proof.
 exact (trl_of_chkW 6 ltac:(lia) (endW 6 25 434) _ 6974%nat 1742%nat 1742%nat Gx
    six_chk six_x (le_n _) six_exp).
Qed.
