(* lin3xw9_root (stage lin3xw9): ROW 0 UNDER ITS CEILING AT u  ->  THE ROOT IS STILL UNDER ITS LIMIT AT 4(u+3)-1, SO rootDate >= 4(u+3).
   The root analogue of lin3xw7_link.down_safe, from lin3exv_edge.root_linked / four_between at i = 0 (the root is the row "below" row 0).
   deadline : row 0 under its ceiling at Lk (k-5) - 1  ->  Lk (k-5) <= rM k 0  (row 0's deadline, the first clause of TopSafe). *)
From L3 Require lin3xu0_row lin3xw7_link lin3xw7_top lin3xw3_top lin3e546_gate lin3e27_geo lin3e83_law lin3exv_edge lin3exv_law lin3exv_rows lin3w11_rows lin3w11_mass lin3w13_rootg lin3h68_root
  lin3e547_product lin3e671_law lin3e548_cut lin3e668_law lin3e259_index lin3e570_row lin3e573_order lin3e41_tow lin3e38_lvl lin3e20_zone lin3e39_inst lin3e223_place lin3e555_order lin3e257_measured lin3e504_hist lin3e38_k2.
From Coq Require Import Arith ZArith Lia.
Local Open Scope Z_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation dM := lin3e41_tow.dM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation increase := lin3e547_product.increase.

Lemma inc_mono (q Q:nat) : (q<=Q)%nat -> increase q<=increase Q.
Proof.
 intro H. induction H as [|Q H IH];[lia|]. destruct (lin3h68_root.increase_step Q) as (A & B). change lin3e27_geo.lam2 with 68317413376 in B. lia.
Qed.
Lemma limit_down k (q Q:nat) : (7<=k)%nat -> (q<=Q)%nat -> lin3e546_gate.rootLimit k Q -> lin3e546_gate.rootLimit k q.
Proof.
 intros K H L. apply lin3e547_product.full_limit. apply lin3e547_product.full_limit in L. pose proof (inc_mono q Q H) as I.
 assert (S0:0<=lin3e547_product.startMass k) by (rewrite lin3w13_rootg.start_form;pose proof (lin3w13_rootg.due_nn k K);pose proof (lin3w13_rootg.kap_nn k K);lia).
 refine (Z.le_trans _ _ _ _ L). apply Z.mul_le_mono_nonneg_r;[exact S0|exact I].
Qed.
Lemma date_after k (Q:nat) : (7<=k)%nat -> lin3e546_gate.rootLimit k Q -> (Q<rootDate k)%nat.
Proof.
 intros K L. destruct (lin3e671_law.root_date k K) as (_ & N). destruct (Nat.lt_ge_cases Q (rootDate k)) as [H|H];[exact H|].
 exfalso. exact (N (limit_down k _ _ K H L)).
Qed.

Theorem root_safe k t : (7<=k)%nat -> (3<=t)%nat -> rowPrice (rD k 0) (rR k 0) (t-3)<=dM (rD k 0) -> (4*t<=rootDate k)%nat.
Proof.
 intros K T H. pose proof (lin3exv_edge.root_linked k (rD k 0) (rR k 0) t K (lin3xu0_row.row_is k 0 K ltac:(lia)) T) as Lk.
 destruct (lin3exv_edge.four_between k 0 _ _ K Lk) as [F _].
 pose proof (lin3xw7_link.zero_le k 0 (t-3) K ltac:(lia)) as Z0.
 pose proof (lin3xu0_row.row_money k 0 K) as M1. rewrite (lin3xu0_row.row_size k 0 K ltac:(lia)) in M1.
 pose proof (lin3w11_rows.size_ge k 0 K) as Sg.
 change (lin3e38_lvl.PL k (S (S 0))) with (lin3e20_zone.Pnx (lin3e38_lvl.PL k 1)) in M1,Sg. unfold lin3e20_zone.Pnx in M1,Sg.
 set (U:=lin3e38_lvl.PL k 1) in *. set (X:=4^Z.of_nat U) in *.
 replace (4^Z.of_nat (4*U+8)) with (65536*X^4) in M1
   by (unfold X;rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z.pow_add_r by lia;replace (Z.of_nat 4*Z.of_nat U) with (Z.of_nat U*4) by lia;rewrite Z.pow_mul_r by lia;change (4^Z.of_nat 8) with 65536;ring).
 pose proof (proj1 (lin3exv_law.mm_big _ (lin3w11_mass.lam_big 0))) as Mb.
 assert (XU:256*(Z.of_nat U-4)<=X).
 { unfold X. replace (Z.of_nat U) with (4+(Z.of_nat U-4)) at 2 by lia. rewrite Z.pow_add_r by lia. change (4^4) with 256.
   pose proof (Z.pow_gt_lin_r 4 (Z.of_nat U-4) ltac:(lia) ltac:(lia)). lia. }
 set (x:=valueAt (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (4*t-1) (2*t)) in *.
 set (x':=valueAt (rD k 0) (rR k 0) (t-3) 0) in *. set (m:=lin3exv_law.mm (lin3e39_inst.lamT 0)) in *.
 set (y:=dM (rD k 0)) in *. set (p:=rowPrice (rD k 0) (rR k 0) (t-3)) in *.
 assert (X1:1<=X) by (unfold X;apply (Z.pow_le_mono_r 4 0);lia).
 assert (G:8*x<=X).
 { clearbody x x' m y p X. destruct (Z_le_gt_dec (8*x) X) as [G|G];[exact G|exfalso].
   assert (X4:X<=X^3) by (rewrite <-(Z.pow_1_r X) at 1;apply Z.pow_le_mono_r;lia).
   assert (C:(m-2)*(262144*X^3)*X<(m-2)*(262144*X^3)*(8*x)) by (apply Z.mul_lt_mono_pos_l;[nia|lia]).
   assert (B:m*(x'+65*X)<=m*(16384*X^4+65*X)) by (apply Z.mul_le_mono_nonneg_l;lia).
   replace (X^4) with (X^3*X) in B by ring. assert (D:65*X<=X^3*X) by nia. nia. }
 cut (4*t-1<rootDate k)%nat;[lia|]. apply (date_after k (4*t-1) K). apply lin3e547_product.full_limit.
 pose proof (lin3exv_rows.root_mass_at k (4*t-1)%nat (2*t)%nat K ltac:(lia)) as E. fold x in E.
 assert (I:increase (4*t-1)=lin3e555_order.gainAt (lin3e39_inst.lamT 0) (4*t-1) (2*t)).
 { unfold lin3e547_product.increase,lin3e259_index.markerAt. cbv zeta. rewrite Nat.sub_diag,Nat.add_0_l.
   replace ((4*t-1+1)/2)%nat with (2*t)%nat by (apply (Nat.div_unique (4*t-1+1) 2 (2*t) 0);lia). reflexivity. }
 rewrite I,<-E. rewrite lin3w13_rootg.limit_form,lin3w13_rootg.m2_form. change (lin3e39_inst.kapT k 0) with (lin3e38_k2.kap2K k).
 change (lin3e39_inst.lamT 0-1) with 68317413375. change (lin3e223_place.upperP k) with U. fold X.
 pose proof (Z.mul_div_le (X-(12*Z.of_nat U+16)) 4 ltac:(lia)) as D1. pose proof (Z.mod_pos_bound (X-(12*Z.of_nat U+16)) 4 ltac:(lia)) as D2.
 pose proof (Z.div_mod (X-(12*Z.of_nat U+16)) 4 ltac:(lia)) as D3.
 assert (x<=(X-(12*Z.of_nat U+16))/4) by lia. lia.
Qed.

Theorem deadline k : (8<=k)%nat -> rowPrice (rD k 0) (rR k 0) (lin3xw3_top.Lk (k-5)-1)<=dM (rD k 0) -> (lin3xw3_top.Lk (k-5)<=lin3xu0_row.rM k 0)%nat.
Proof.
 intros K H. pose proof (lin3xw7_top.Lk_pos (k-5)) as P. set (L:=lin3xw3_top.Lk (k-5)) in *.
 replace (L-1)%nat with (L+2-3)%nat in H by lia. pose proof (root_safe k (L+2) ltac:(lia) ltac:(lia) H) as R.
 change (lin3xu0_row.rM k 0) with (S ((rootDate k-12)/4)).
 assert (L-1<=(rootDate k-12)/4)%nat by (apply Nat.div_le_lower_bound;lia). lia.
Qed.
