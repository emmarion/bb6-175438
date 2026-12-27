(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From L3 Require Import d26_to_e65_const e105_to_e608_balance e12_to_e17_bval e197_bounds_to_dash e206_to_e742_upper e22_to_e55_even e29_to_e55_aoff
 e52_to_e53_q3 e56_to_e57_ev e67_to_e72_word e72_to_e76_stop e74_to_e196_spill e74_to_e84_seq e84_to_e714_step e84_to_zq_form.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e606_offset.
Import Individual62 lin3e406_eval lin3e197_guard lin3e91_chain lin3e84_seq lin3e22_chk lin3e23_end lin3e35_kap lin3e56_memo lin3e72_ind lin3e65_const
 lin3b1_jump.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma ev_four p x : EvEK p x mod 4=0.
Proof.
 assert (H:exists t,16^Z.of_nat p=15*t+1).
 { induction p as [|p (t & T)].
   - exists 0. reflexivity.
   - exists (16*t+1). rewrite Nat2Z.inj_succ,Z.pow_succ_r,T by lia. lia. }
 destruct H as [t H]. unfold EvEK. rewrite H. lia.
Qed.
Lemma size_mod i : (2<=i)%nat ->
 (1<=P0K i)%nat /\ Z.of_nat (P0K i) mod 4=3.
Proof.
 intro H. unfold P0K,lK. replace (i-1)%nat with (S (i-2)) by lia.
 cbn [LpN]. lia.
Qed.
Lemma lp_one p : (1<=p)%nat -> Z.of_N (LpN p) mod 4=1.
Proof. destruct p;[lia|]. cbn [LpN]. lia. Qed.
Lemma level_offset m :
 (minGap m-thrD m) mod 4=(3-tAS m) mod 4.
Proof.
 destruct (size_mod (S (S m)+2) ltac:(lia)) as [P A].
 pose proof (lp_one _ P) as L.
 rewrite minimum by lia. unfold thrD,cFS. rewrite roomNeed_eq.
 pose proof (ev_four (lp (seqL (S m))) (lin3e23_end.x0N (S (S m)+2))) as V.
 remember (lp (seqL (S m))) as y eqn:E. rewrite lp_S in E.
 rewrite aL_S. lia.
Qed.
End lin3e606_offset.

Module lin3e608_base.
Import Individual62 lin3e16_child lin3e65_child lin3e69_lci lin3e69_size lin3e29_first lin3e606_offset lin3e213_train lin3b1_jump lin3e17_abs
 lin3e17_val lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma ff_scaled p : exists f, FF p=4*f.
Proof.
 unfold FF. rewrite <-p4_eq. replace (p+2)%nat with (S (S p)) by lia.
 rewrite fourS. eexists. reflexivity.
Qed.
Lemma ucr_one p y : UcR p y 4 mod 4=1.
Proof.
 destruct (ff_scaled p) as [f H]. unfold UcR. rewrite H.
 replace (22*(4*f)^2-120*(Z.of_nat p+3)*(4*f+1)-127-30*(4*f)*y-15*(4-4))
 with (4*(88*f*f-30*(Z.of_nat p+3)*(4*f+1)-32-30*f*y)+1) by ring. lia.
Qed.
Lemma sv_four p x : EvES p x mod 4=0.
Proof.
 destruct (pow16_15 p) as [t [_ T]]. unfold EvES. rewrite T. lia.
Qed.
Lemma debt_four p : (1<=p)%nat -> Z.of_nat p mod 4=2 ->
 Z.of_N (absQ (6*LpN p-4) (dtsN p)) mod 4=0.
Proof.
 intros H E. rewrite absQ_k by lia. pose proof (qKv_k p H).
 unfold LN_ in *. pose proof (lp_one p H). lia.
Qed.
End lin3e608_base.

Module lin3e332_fold.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma compare_new (a b c d:Z) : a<=b -> b+3*c+9*16411559+5<=d -> a+3*c+9*16411559+5<=d.
Proof. lia. Qed.
End lin3e332_fold.

Module lin3e358_cover.
Import String lin3e93_sweep.
Local Open Scope string_scope. Local Open Scope nat_scope. Local Open Scope list_scope.
Definition level_price:=p4 (N.to_nat 16411559-15).
End lin3e358_cover.

Module lin3e91_inst.
Import lin3b1_jump lin3e35_kap lin3e53_e3 lin3e22_chk lin3e23_end lin3e84_seq lin3e91_chain.
Local Open Scope Z_scope.
Lemma e4_thrD_b : (Z.of_N lin3e84_d4.r4_cF + (10 * Z.of_N (LpN (P0K (S 3 + 2))) + EvEK 15698 (lin3e23_end.x0N (S 3 + 2)) + 6 * Z.of_nat 15698 + 20) <=? 2 ^ 62810) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma e4_thrD : thrD 2 <= 2 ^ 62810.
Proof.
  unfold thrD. rewrite roomNeed_eq, perf04_lp.lp4_eq, lin3e84_i4.cF4_eq. apply Z.leb_le. exact e4_thrD_b.
Qed.
End lin3e91_inst.

Module lin3e358_buffer.
Import Individual62 lin3e35_kap lin3e197_dash lin3e206_toll lin3e358_cover lin3e332_fold lin3e213_train lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma protected (P:N) : (62818<=P)%N ->
 4^62802<=p4 (N.to_nat P-16).
Proof. intro H. rewrite p4_eq. apply Z.pow_le_mono_r;lia. Qed.
Lemma discount P : (16<=P)%N ->
 p4 (N.to_nat P-15)=4*p4 (N.to_nat P-16).
Proof.
 intro H. replace (N.to_nat P-15)%nat with (S (N.to_nat P-16)) by lia. apply fourS.
Qed.
Definition reserve6 := p4 (N.to_nat 16411559-16).
Lemma extra_room : credit 2+9*Z.of_N 16411559+5<=reserve6.
Proof.
 unfold credit. rewrite !p4_eq.
 assert (E:Z.of_nat (S (wide (P0K (S (S 2)+2))))=62800) by (vm_compute; reflexivity).
 rewrite E. change (Z.of_N 16411559) with 16411559.
 assert (B:2^62810+3*4^62800+9*16411559+5<=4^62802)
    by (apply Z.leb_le; vm_compute; reflexivity).
 pose proof lin3e91_inst.e4_thrD as T.
 exact (Z.le_trans _ _ _ (compare_new _ _ _ _ T B) (protected 16411559 ltac:(discriminate))).
Qed.
Lemma budget_algebra a b c d :
 d=4*b -> a+9*c+5<=b -> a+3*b<=d-9*c-5.
Proof. intros. lia. Qed.
Lemma price_credit : credit 2+3*reserve6<=level_price-9*Z.of_N 16411559-5.
Proof.
 exact (budget_algebra (credit 2) reserve6 (Z.of_N 16411559) level_price
  (discount 16411559 ltac:(discriminate)) extra_room).
Qed.
End lin3e358_buffer.

Module lin3e358_tail.
Import String lin3e358_cover lin3e91_sweep.
Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Lemma binary_price p c :
 (level_price-9*Z.of_nat (N.to_nat p)-5<=Z.of_N (aO 1 c) ->
  level_price-9*Z.of_N p-5<=Z.of_N (aO 1 c))%Z.
Proof. lia. Qed.
End lin3e358_tail.
