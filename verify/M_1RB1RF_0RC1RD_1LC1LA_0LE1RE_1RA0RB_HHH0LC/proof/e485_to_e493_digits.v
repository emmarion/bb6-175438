(* 4 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import e22_aend_to_aend e28_to_e28_merge e28_to_xs8_can e35_to_e702_origin e89_to_e493_accept e9_to_e16_pi.
From L3 Require lin3e93_sweep.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e485_value.
Local Open Scope Z_scope.
Lemma radix e : Z.of_N (4^N.of_nat e)=4^Z.of_nat e.
Proof. rewrite N2Z.inj_pow,nat_N_Z. reflexivity. Qed.
End lin3e485_value.

Module lin3e509_shift.
Import lin3s7_blk lin3e28_cert.
Theorem shifted_ok x h : (2<=h)%nat -> x mod 64=32 ->
 okW (lowW x h) ->
 okb (lowW (4*x+32) (S h))=true /\ okb (lowW (4*(4*x+28)) (h+1))=true.
Proof.
 intros H D O. split;apply okW_okb.
 - rewrite <-Nat.add_1_r.
   refine (scale_suffix 2 1 h x _ 32 160 H D _ eq_refl ltac:(split;discriminate) O).
   change (4^N.of_nat 1) with 4. lia.
 - apply (lin3e22_climb.short_word (h+2) (h+1) _ ltac:(lia)).
   refine (scale_suffix 2 2 h x _ 32 624 H D _ eq_refl ltac:(split;discriminate) O).
   change (4^N.of_nat 2) with 16. lia.
Qed.
End lin3e509_shift.

Module lin3e493_window.
(* A landing word and the two low words read by a merge. The second
   digit may not be 3. The first digit is unrestricted. *)
Import List lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e22_climb lin3e28_crit lin3e28_merge lin3e35_kap lin3e35_hcr lin3e35_cst
 lin3e35_wok lin3e485_value lin3e509_shift.
Local Notation B h := (4^N.of_nat h).

Definition ready (h:nat) (x:N) :=
  x mod 64 = 32 /\ okW (lowW x h) /\
  4*x+28+B h <= B (S (S h)) /\ ((4*x+28)/B h) mod 4 <> 3.

Lemma space k h : (3<=k)%nat -> (k+4<=h)%nat ->
  4*N.of_nat (2*PK k+1)+7<=B (k+4) /\ 5*N.of_nat (2*PK k+1)+16<B h.
Proof.
  intros K H. pose proof (P_l k). pose proof (lK_4 k ltac:(lia)).
  assert (B (k+4)<=B h) by (apply N.pow_le_mono_r; lia).
  replace (N.of_nat (k+4)) with (N.of_nat k+4) in * by lia.
  rewrite N.pow_add_r in *. change (4^4) with 256 in *. lia.
Qed.

Lemma read k h x : (3<=k)%nat -> (k+4<=h)%nat ->
  (2*(k+4)+h+2<=PK k)%nat -> ready h x ->
  mwin true (PK k) (k+4) h (B (S (S h))-(4*x+28)) = true.
Proof.
  intros K H P (R & O & U & Top).
  destruct (shifted_ok x h ltac:(lia) R O) as [G J].
  destruct (space k h K H) as [S1 S2].
  set (M:=B (S (S h))) in *.
  assert (E : M=4*B (S h)) by apply pow4_S.
  assert (F : B (S h)=4*B h) by apply pow4_S.
  assert (V : (4*x+32) mod 64=32).
  { pose proof (N.div_mod x 64 ltac:(lia)).
    clear - H0 R. symmetry. apply (N.mod_unique _ _ (4*(x/64)+2)); lia. }
  assert (T : crB4 (S (PK k)) (S h) (4*x+32)=true).
  { unfold crB4. rewrite G. cbn [andb]. apply N.leb_le.
    pose proof (Tv_lowW (4*x+32) (S h)) as L. fold M in L |- *.
    rewrite (N.mod_small _ M) in L by (clear - U S2;lia). clear - L U S2;lia. }
  assert (D : (M-(4*x+28)) mod 4=0).
  { replace (M-(4*x+28)) with ((B (S h)-x-7)*4) by (clear - E;lia).
    apply N.Div0.mod_mul. }
  clear - K H P T V J D Top U S1 S2 M.
  unfold mwin. cbv zeta. fold M.
  replace ((M+4-(M-(4*x+28))) mod M) with (4*x+32)
    by (replace (M+4-(M-(4*x+28))) with (4*x+32) by (clear - U S2;lia); symmetry; apply N.mod_small; clear - U S2;lia).
  replace ((M-(M-(4*x+28))) mod M) with (4*x+28)
    by (replace (M-(M-(4*x+28))) with (4*x+28) by (clear - U S2;lia); symmetry; apply N.mod_small; clear - U S2;lia).
  rewrite T,J,D,V.
  rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le,!negb_true_iff,!N.eqb_neq.
  clear - K H P Top U S1 S2. repeat split; try reflexivity; try assumption; lia.
Qed.

(* The coordinate change is valid across a carry, even for a signed x.
   Converting the result to N requires a separate room check. *)
Local Open Scope Z_scope.
Lemma phase k h x :
  (3<=k)%nat -> (S h<=PK k)%nat ->
  let P:=PK k in let r:=(AP P+1-x) mod mZ h in
  exists q, 12*Z.of_nat P+16+4*r = q*4^Z.of_nat (S (S h)) - (4*x+28).
Proof.
  intros K H P r. set (M:=4^Z.of_nat (S (S h))).
  assert (E : M=4*mZ h) by
    (unfold M,mZ; rewrite (Nat2Z.inj_succ (S h)),Z.pow_succ_r by lia; reflexivity).
  assert (G : (M | 4^Z.of_nat (S P))) by (apply lin3e35_wok.pow_divide; unfold P; lia).
  destruct G as [q G]. pose proof (AP_K k K) as A. fold P in A.
  pose proof (pow4_L P) as L. pose proof (mZ_pos h).
  exists (8*q-(AP P+1-x)/mZ h).
  unfold r. rewrite Z.mod_eq by lia. rewrite E in G |- *. ring_simplify in G. ring_simplify. lia.
Qed.

Lemma flip k h x :
  (3<=k)%nat -> (S h<=PK k)%nat -> ready h x ->
  let P:=PK k in let r:=(AP P+1-Z.of_N x) mod mZ h in
  Z.to_N ((12*Z.of_nat P+16+4*r) mod 4^Z.of_nat (S (S h))) =
    (B (S (S h))-(4*x+28))%N.
Proof.
  intros K H (_ & _ & U & _) P r.
  destruct (phase k h (Z.of_N x) K H) as [q D]. fold P r in D.
  assert (T:(0<B h)%N) by (pose proof (N.pow_nonzero 4 (N.of_nat h) ltac:(lia));lia).
  apply N2Z.inj_lt in T. apply N2Z.inj_le in U.
  rewrite !N2Z.inj_add,N2Z.inj_mul,radix in U.
  apply N2Z.inj. rewrite Z2N.id by (apply Z.mod_pos_bound; lia).
  rewrite N2Z.inj_sub by (apply N2Z.inj_le;rewrite N2Z.inj_add,N2Z.inj_mul,radix; lia).
  rewrite N2Z.inj_add,N2Z.inj_mul,radix. symmetry.
  apply (Z.mod_unique _ _ (q-1)); [left; lia|ring_simplify; lia].
Qed.
End lin3e493_window.

Module lin3e493_word.
Import List lin3k_phi lin3s7_blk lin3r20_jumpc lin3e22_climb lin3e28_merge lin3e35_kap lin3e35_wok lin3e493_window.
Local Notation B h := (4^N.of_nat h).

(* The adjusted value 4x+28 has leading digits 30 or 31 in base four.
   Either choice leaves room for the merge. *)
Lemma ordinary k : (3<=k)%nat ->
  let h:=hK k in let x:=Tv (omK k) in ready h x /\ B h<=4*x+28.
Proof.
  intros K h x. pose proof (omK_Tv k) as T. fold h x in T. rewrite pow4_S in T.
  assert (G:B (k+4)<=B h) by (pose proof (h_bd k K); apply N.pow_le_mono_r; unfold h; lia).
  rewrite Nat2N.inj_add, N.pow_add_r in G. change (B 4) with 256 in G.
  assert (H:64<=B h) by (change (B 3<=B h); pose proof (h_bd k K); apply N.pow_le_mono_r; unfold h; lia).
  assert (A:12*B h<=4*x+28<14*B h) by lia.
  split; [|lia]. split.
  - unfold x,omK. rewrite lin3s7_blk.Tv_app. change ((16*Tv (bodyK k)+32) mod 64=32).
    pose proof (N.div_mod (Tv (bodyK k)) 4 ltac:(lia)) as V.
    rewrite Tv_mod4 in V. symmetry. apply (N.mod_unique _ _ (Tv (bodyK k)/4)); lia.
  - split.
    + destruct (omK_ok k [pB;pD] 7 eq_refl ltac:(cbn;lia) ltac:(lia)) as (l & s & Q & _).
      unfold x,h. rewrite <-omK_len, lowW_Tv by apply omK_NF. exact (okGS_plain _ _ _ (omK_NF k) Q).
    + split; [rewrite !pow4_S; lia|].
      assert (12<=(4*x+28)/B h) by (apply N.div_le_lower_bound;lia).
      assert ((4*x+28)/B h<14) by (apply N.div_lt_upper_bound;lia).
      pose proof (N.div_mod ((4*x+28)/B h) 4 ltac:(lia)). lia.
Qed.

Theorem mwin_K k : (3<=k)%nat ->
  let P:=PK k in let h:=hK k in
  mwin true P (k+4) h (Z.to_N ((12*Z.of_nat P+16+4*clK k) mod 4^Z.of_nat (S (S h))))=true.
Proof.
  intros K P h. destruct (ordinary k K) as [R _]. pose proof (h_bd k K).
  pose proof (P_l k). unfold lK in H0. pose proof (LpN_lin (k-1)).
  unfold P,h,clK. rewrite (flip k (hK k) _ K ltac:(lia) R). apply read; [exact K|lia|lia|exact R].
Qed.
End lin3e493_word.
