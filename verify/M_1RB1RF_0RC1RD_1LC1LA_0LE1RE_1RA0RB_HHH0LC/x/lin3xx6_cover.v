(* lin3xx6_cover (lin3xx6, 2026-12-25): GAP_occ_three6 IS CLOSED.
   occ_three_edge : C = 3 mod 4 and 15 A <= 352 X give a root part (Cr = S C, the occupied root occR FE).  Its walk was lin3xv7_slot.three_walk already; its law is
                    lin3xx6_three.threeE_law, where the child of the visit is ready for every hit y with 15y+16 <= 44*4^(2P+4) (lin3xx6_climb.tail_roomE), not only 8y+8 <= 23*4^(2P+4).
   root_cover11   : lin3xx4_cover.root_cover10 without GAP_occ_three6: ROOT_OK \/ GAP_mid_one.  Not a statement that the machine never halts. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xx6_three lin3xx4_cover lin3xv7_cover lin3xv7_slot lin3ya6_parts lin3ya6_k3 lin3ya6_again.
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3e671_law.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e573_order.valueAt rootDate upperP.
Local Notation contact := lin3x05_guard.contact.
Section Cover11.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Local Notation occE := (lin3ya8_z_xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 lin3f27_link.FE)).
(* the root part alone, over any rows that take one more visit *)
Theorem occ_threeE_B : 7<=k -> C mod 4=3 -> (15*(12*Z.of_nat P+16+4*contact k)<=352*4^Z.of_nat P)%Z -> lin3ya6_parts.RootLawAgain n0 occE.
Proof.
 intros K M X B B1 c Ag At.
 assert (O:C mod 2=1) by exact (lin3xv7_cover.odd_three _ M).
 replace (lin3ya8_z_xt2_prod.rearG n0 occE B1) with (lin3xt2_site.leanRearR k (lin3ya6_one.occBot k B1)).
 - exact (lin3xx6_three.threeE_law n B B1 c K M (lin3ya6_k3.three_price k K M X) X Ag At).
 - unfold lin3ya8_z_xt2_prod.rearG,lin3ya8_z_xt2_prod.ofOld,lin3xs4_roots.occR,lin3xt2_site.leanRearR,lin3ya6_one.occBot. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rPay lin3xs4_product.rSv].
   rewrite (lin3x05_slot.mark_odd _ O). unfold lin3xs4_product.baseOf. cbn [lin3xs4_product.rPay lin3xs4_product.rSv].
   destruct (lin3e720_land.slots k (S C)) as [[[m G] a] b]. reflexivity.
Qed.
Hypotheses (Kz:k=z+7) (P64:(64<=lin3e83_law.pK k)%Z).
Theorem occ_three_edge mm : lin3xs4_parts.Vis n0 mm -> C mod 4=3 -> (15*(12*Z.of_nat P+16+4*contact k)<=352*4^Z.of_nat P)%Z -> lin3ya8_z_xv2_cover.ROOT_OK n0 z mm.
Proof.
 intros V M Hl. pose proof (lin3xv5_cover.K7 n0 z Kz) as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC.
 pose proof (lin3ya6_k3.three_price k K M Hl) as Pr.
 exists (S C),occE. split.
 - intros _. exact (lin3xv7_slot.three_walk n0 z mm Kz P64 BC M (proj2 (proj2 Pr)) Hl V).
 - intros U1 c At. exact (occ_threeE_B K M Hl _ _ c (lin3ya6_again.any_again k U1 K M (lin3x05_one.root_large k K)) (lin3ya6_parts.root_bare n0 U1 c At)).
Qed.
Theorem root_cover11 mm : lin3xs4_parts.Vis n0 mm -> lin3ya8_z_xv2_cover.ROOT_OK n0 z mm \/ lin3xv2_cover.GAP_mid_one k.
Proof.
 intro V. destruct (lin3xx4_cover.root_cover10 n0 z Kz P64 mm V) as [O|[G|(M & _ & Hl)]].
 - left. exact O.
 - right. exact G.
 - left. exact (occ_three_edge mm V M Hl).
Qed.
End Cover11.
