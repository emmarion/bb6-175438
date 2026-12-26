(* lin3xv7_cover (lin3xv7, 2026-12-25): THE ROOT COVER with the ladder in place, over the shared base.
   ladder_one_ok   C = 1 mod 4, 352 X < 15 A, x <= AP: a root part at one visit and at two (GAP_occ_one2 is gone).
   ladder_three_ok C = 3 mod 4, 352 X < 15 A, x <= AP, except 399.9 X < 15 A <= 472 X, one visit and two.
   three_edge_ok   C = 3 mod 4, contact up to 23/4 X (was 11/2 X): the visit of lin3ya6 with the walk of lin3xv7_slot.
   root_cover4     lin3ya6_k3.root_cover3 without GAP_occ_one2, and with GAP_occ_three2 shrunk to two explicit strips (GAP_occ_three4).  Not a statement that the machine never halts. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3ya6_k3 lin3ya8_z_xv2_cover lin3xv2_cover lin3xv5_cover lin3xs4_parts lin3e83_law lin3x05_guard lin3e9_unit lin3e772_index lin3e774_residue lin3e775_seed lin3xu2_seed lin3xu2_core lin3xv7_num lin3xv7_root lin3xv7_three lin3xv7_slot lin3ya6_parts lin3ya6_again lin3x05_one lin3w22_mid lin3e257_measured lin3e504_hist lin3e259_index lin3e786_switch lin3xs4_roots lin3ya8_z_xt2_prod lin3e38_sz lin3e38_lvl lin3e38_win lin3e42_fast lin3f27_link.
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e671_law.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e227_upper.tollL rootDate lin3e699_guard.lastTurn upperP lin3e9_unit.AP.
Local Notation contact := lin3x05_guard.contact.
Local Notation AP := lin3e9_unit.AP.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Section Gaps4.
Variable k : nat.
Local Notation X := (4^Z.of_nat (upperP k))%Z.
Local Notation A := (12*Z.of_nat (upperP k)+16+4*contact k)%Z.
(* what stays at C = 3 mod 4.  First strip: below the ladder, contact above 23/4 X: only the root's visit is missing (lin3ya6_parts.occ_three23_B stops there); its walk is lin3xv7_slot.three_walk.  Second strip: rung 0 where the rest of the fee, 1 mod 4, is too small for the word W(2P+2) *)
Definition GAP_occ_three4 : Prop := rootDate k mod 4=3 /\ ((23*X<4*contact k /\ 15*A<=352*X) \/ (3999*X<150*A /\ 15*A<=472*X))%Z.
End Gaps4.
Lemma odd_one m : m mod 4=1 -> m mod 2=1.
Proof. intro M. pose proof (Nat.div_mod_eq m 4). pose proof (Nat.div_mod_eq m 2). pose proof (Nat.mod_upper_bound m 2 ltac:(lia)). lia. Qed.
Lemma odd_three m : m mod 4=3 -> m mod 2=1.
Proof. intro M. pose proof (Nat.div_mod_eq m 4). pose proof (Nat.div_mod_eq m 2). pose proof (Nat.mod_upper_bound m 2 ltac:(lia)). lia. Qed.
Lemma small_level P : 976<=P -> (1000*(12*Z.of_nat P+16)<=4^Z.of_nat P)%Z.
Proof.
 induction 1 as [|m H IH]. - apply Z.leb_le. vm_compute. reflexivity.
 - rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Section Cover4.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Hypotheses (Kz:k=z+7) (P64:(64<=lin3e83_law.pK k)%Z).
(* the register is far larger than the level: every rung up to 2 is in range *)
Lemma rung_room j : j<=2 -> k+5+j<P /\ j<=P/2.
Proof.
 intro J. pose proof (lin3xv5_cover.K7 n0 z Kz) as K. destruct (lin3e42_fast.regA_PL k 1 ltac:(lia)) as (Rg & _). pose proof (proj1 Rg) as B. change (lin3e38_lvl.PL k 1) with P in B.
 pose proof (lin3e38_win.P2_ka k ltac:(lia)) as S0. change (Pnx (PK k)) with P in S0.
 split;[lia|]. apply Nat.div_le_lower_bound;lia.
Qed.
(* which rung: x <= AP lies on rung 0 or rung 1 *)
Lemma rung_of : C mod 2=1 -> (contact k<=AP P)%Z -> (352*4^Z.of_nat P<15*(12*Z.of_nat P+16+4*contact k))%Z ->
 (15*(12*Z.of_nat P+16+4*contact k)<=472*4^Z.of_nat P)%Z /\ lin3xu2_core.onStrip P 0 (contact k) \/
 (472*4^Z.of_nat P<15*(12*Z.of_nat P+16+4*contact k))%Z /\ lin3xu2_core.onStrip P 1 (contact k).
Proof.
 intros Od Cap Lo. pose proof (lin3xv5_cover.K7 n0 z Kz) as K. destruct (lin3xv7_root.root_nums k K Od) as (Rg & _). pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA.
 pose proof (lin3e774_residue.scaleS P) as S1. pose proof (proj1 Rg) as B. assert (Sp:lin3e774_residue.scale (S (P-1))=lin3e774_residue.scale P) by (f_equal;lia).
 unfold lin3xu2_core.onStrip,lin3e775_seed.lowStart,lin3e772_index.chargeAt. cbn [lin3xu2_seed.raise].
 change (4^Z.of_nat P)%Z with (lin3e774_residue.scale P) in *. rewrite ?Sp,?S1. set (X:=lin3e774_residue.scale P) in *.
 destruct (Z_le_gt_dec (15*(12*Z.of_nat P+16+4*contact k)) (472*X)) as [H|H];[left|right];(split;[lia|]);split;lia.
Qed.
Theorem ladder_one_ok mm : lin3xs4_parts.Vis n0 mm -> C mod 4=1 -> (contact k<=AP P)%Z -> (352*4^Z.of_nat P<15*(12*Z.of_nat P+16+4*contact k))%Z -> lin3ya8_z_xv2_cover.ROOT_OK n0 z mm.
Proof.
 intros V M Cap Lo. pose proof (lin3xv5_cover.K7 n0 z Kz) as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC.
 assert (Ex:exists j,j<=2 /\ lin3xu2_core.onStrip P j (contact k)) by (destruct (rung_of (odd_one _ M) Cap Lo) as [(_ & O)|(_ & O)];[exists 0|exists 1];(split;[lia|exact O])).
 destruct Ex as (j & J & On). destruct (rung_room j J) as (J1 & J2). exists C,(lin3xv7_root.casR k j F1). split.
 - intros _. exact (lin3xv7_root.rung_walk n0 z mm j Kz P64 BC M J1 J2 Cap On V).
 - exact (lin3xv7_root.rung_law n0 j F1 K (odd_one _ M) J1 Cap On).
Qed.
Theorem ladder_three_ok mm : lin3xs4_parts.Vis n0 mm -> C mod 4=3 -> (contact k<=AP P)%Z -> (352*4^Z.of_nat P<15*(12*Z.of_nat P+16+4*contact k))%Z ->
 (150*(12*Z.of_nat P+16+4*contact k)<=3999*4^Z.of_nat P \/ 472*4^Z.of_nat P<15*(12*Z.of_nat P+16+4*contact k))%Z -> lin3ya8_z_xv2_cover.ROOT_OK n0 z mm.
Proof.
 intros V M Cap Lo W. pose proof (lin3xv5_cover.K7 n0 z Kz) as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC. destruct (lin3xv7_root.root_nums k K (odd_three _ M)) as (Rg & _ & _ & X3 & _).
 assert (Ex:exists j,j<=2 /\ lin3xu2_core.onStrip P j (contact k) /\ (150*lin3e772_index.chargeAt P (lin3xu2_core.lowered P j (contact k))<=3999*lin3e774_residue.scale P)%Z).
 { destruct (rung_of (odd_three _ M) Cap Lo) as [(H & O)|(H & O)].
   - exists 0. split;[lia|]. split;[exact O|]. assert (E1:lin3xu2_core.lowered P 0 (contact k)=contact k) by (unfold lin3xu2_core.lowered;cbn [lin3xu2_seed.raise];apply Z.sub_0_r). rewrite E1. unfold lin3e772_index.chargeAt. change (4^Z.of_nat P)%Z with (lin3e774_residue.scale P) in *. lia.
   - exists 1. split;[lia|]. split;[exact O|]. exact (lin3xv7_three.rung_low P 1 (contact k) Rg ltac:(pose proof (proj1 Rg);lia) X3 Cap O (le_n _)). }
 destruct Ex as (j & J & On & Wj). destruct (rung_room j J) as (J1 & J2). exists C,(lin3xv7_root.casR k j FV). split.
 - intros _. exact (lin3xv7_three.rung_walk_three n0 z mm j Kz P64 BC M J1 J2 Cap On Wj V).
 - exact (lin3xv7_root.rung_law n0 j FV K (odd_three _ M) J1 Cap On).
Qed.
Theorem three_edge_ok mm : lin3xs4_parts.Vis n0 mm -> C mod 4=3 -> (4*contact k<=23*4^Z.of_nat P)%Z -> lin3ya8_z_xv2_cover.ROOT_OK n0 z mm.
Proof.
 intros V M H. pose proof (lin3xv5_cover.K7 n0 z Kz) as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC. destruct (lin3xv7_root.root_nums k K (odd_three _ M)) as (Rg & _ & _ & X3 & X0).
 pose proof (lin3w22_mid.upper_big k K) as U. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (proj1 Rg) as B.
 assert (Hl:(15*(12*Z.of_nat P+16+4*contact k)<=352*4^Z.of_nat P)%Z).
 { pose proof (lin3e38_lvl.regPL k 1 ltac:(lia)) as _. pose proof (small_level P B) as Sm. lia. }
 pose proof (lin3ya6_k3.three_price k K M Hl) as Pr.
 exists (S C),(lin3ya8_z_xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 lin3f27_link.FE)). split.
 - intros _. exact (lin3xv7_slot.three_walk n0 z mm Kz P64 BC M (proj2 (proj2 Pr)) Hl V).
 - assert (L:lin3ya6_parts.RootLawAgain n0 (lin3ya8_z_xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 lin3f27_link.FE))).
   { apply (lin3ya6_parts.occ_three23_B n0 K M Pr). cbv zeta.
     change (lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) C (lin3e259_index.markerAt 2 C)) with (contact k).
     assert (E4:exists y,(4^Z.of_nat P=16*y)%Z) by (exists (4^Z.of_nat (P-2))%Z;replace (Z.of_nat P) with (2+Z.of_nat (P-2))%Z by lia;apply Z.pow_add_r;lia).
     destruct E4 as (y & Ey). set (Y:=(4^Z.of_nat P)%Z) in *. assert (D:(4*contact k+4<=23*Y)%Z) by lia.
     pose proof (Z.mul_le_mono_nonneg_l _ _ (256*Y) ltac:(lia) D) as D2. replace (256*Y*(4*contact k+4))%Z with (1024*Y*contact k+1024*Y)%Z in D2 by ring. replace (256*Y*(23*Y))%Z with (5888*(Y*Y))%Z in D2 by ring. lia. }
   intros U1 c At. exact (L _ _ c (lin3ya6_again.any_again k U1 K M (lin3x05_one.root_large k K)) (lin3ya6_parts.root_bare n0 U1 c At)).
Qed.
Theorem root_cover4 mm : lin3xs4_parts.Vis n0 mm ->
 lin3ya8_z_xv2_cover.ROOT_OK n0 z mm \/ lin3xv2_cover.GAP_mid_one k \/ GAP_occ_three4 k \/ lin3xv2_cover.GAP_miss_odd k \/ lin3xv2_cover.GAP_miss_even k.
Proof.
 intro V. destruct (lin3ya6_k3.root_cover3 n0 z Kz P64 mm V) as [O|[G|[G|[G|[G|G]]]]].
 - left. exact O.
 - right. left. exact G.
 - left. destruct G as (M & Lo & Cap). exact (ladder_one_ok mm V M Cap Lo).
 - destruct G as (M & Lo & Cap).
   destruct (Z_le_gt_dec (15*(12*Z.of_nat P+16+4*contact k)) (352*4^Z.of_nat P)) as [H|H];[|].
   { destruct (Z_le_gt_dec (4*contact k) (23*4^Z.of_nat P)) as [H0|H0];[left;exact (three_edge_ok mm V M H0)|do 2 right;left;split;[exact M|left;split;[lia|exact H]]]. }
   destruct (Z_le_gt_dec (150*(12*Z.of_nat P+16+4*contact k)) (3999*4^Z.of_nat P)) as [H1|H1];[left;exact (ladder_three_ok mm V M Cap ltac:(lia) (or_introl H1))|].
   destruct (Z_le_gt_dec (15*(12*Z.of_nat P+16+4*contact k)) (472*4^Z.of_nat P)) as [H2|H2];[do 2 right;left;split;[exact M|right;split;[lia|exact H2]]|].
   left. exact (ladder_three_ok mm V M Cap ltac:(lia) (or_intror (Z.gt_lt _ _ H2))).
 - do 3 right. left. exact G.
 - do 4 right. exact G.
Qed.
End Cover4.
