(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d40_to_r20_jumpc e12_to_e17_bval e19_to_e21_chk
 e21_to_e36_cells e26_to_e485_digits e36_to_e78_old.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e196_entry.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d25_train lin3w_wipe lin3w_episodes lin3d26_debris lin3d26_walk lin3d27_death lin3d31_child
 lin3e13_turn lin3e21_pass lin3e21_res lin3e35_kap lin3e36_res lin3e78_old lin3e35_hcr lin3e19_can lin3r20_jumpc lin3d38_level0.
Local Open Scope nat_scope.
Definition fresh ka i := Bk (P0K ka) (dK ka) (GK ka 0) i.
Lemma birth ka i : rnd (snd (lin3e78_old.chk ka i)) = (fresh ka i,false,true).
Proof.
  unfold lin3e78_old.chk, fresh, Bk, Wk. cbn [snd].
  apply rnd_chW; [apply NF_lowW|unfold hk, lin3e19_can.hOf; match goal with |- N.to_nat (1 - ?x)%N <= _ => destruct x as [|[]]; repeat constructor end].
Qed.
Lemma thaw W B l n r : rnd W = (B,false,true) ->
  cfgR l n (chX W) ([S0]^^4 *> r) -[tm]->+ cfgR l (3+n) (chX B) r.
Proof.
  intro H. pose proof (bridge [] W tE (Forall_nil _) (or_introl eq_refl)) as T.
  rewrite H in T. cbn [app addLast] in T. exact (roundT_sound _ _ _ _ _ l n r T).
Qed.
Definition trainD p r := trainR (dgaps p ++ [6]) r.
Lemma open_gap p r :
  rs (tl0 (fw (dstk (Mdeath (S p) 2)) (repeat Tp 7))) r =
    [S0]^^4 *> [S0]^^(6 * Lp (S p) - 4) *> trainD p r.
Proof.
  pose proof (rs_tl0r (fw (dstk (Mdeath (S p) 2)) (repeat Tp 7)) r
     (startsPO'_fw _ (repeat Tp 7) eq_refl)) as H.
  rewrite Mdeath_cons, fw_dstk_rs, map_S_Mdeath in H.
  change (tl0 (repeat Tp 7)) with (repeat Tp 6) in H.
  rewrite rs_rep_nil in H. unfold trainD. rewrite trainR_app.
  pose proof (Lp_pos (S p)) as P.
  replace (2 + (3 + (3 * (2 * Lp (S p) - 2) + 2))) with (S (4 + (6 * Lp (S p) - 4))) in H by lia.
  rewrite Mdeath_cons. exact (f_equal (@Streams.tl Sym) (eq_sym H)).
Qed.
Definition atFirst ka i l r :=
  cfgR l (3 + fst (lin3e78_old.chk ka i)) (chX (fresh ka i))
     ([S0]^^(6 * Lp (P0K ka) - 4) *> trainD (P0K ka - 1) r).
Theorem open_chunk ka i l r :
  CHr (resL l (fst (lin3e78_old.chk ka i)) (snd (lin3e78_old.chk ka i)))
    (dstk (Mdeath (P0K ka) 2)) (repeat Tp 7) r -[tm]->+ atFirst ka i l r.
Proof.
  unfold atFirst.
  eapply evstep_progress_trans; [apply chunk_walk; [apply dstk_ge2|reflexivity]|].
  assert (H : 1 <= P0K ka) by (unfold P0K; lia).
  destruct (P0K ka) as [|p]; [lia|].
  rewrite open_gap; replace (S p - 1) with p by lia. apply thaw. apply birth.
Qed.
End lin3e196_entry.

Module lin3e196_balance.
Import lin3k_phi lin3e21_pass lin3e21_res lin3e35_kap lin3e36_res lin3e78_old lin3e196_entry lin3e36_ar lin3s7_blk lin3e17_any lin3e21_reg.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma even_prod w : exists t, 2 * (w*w) + 2*w = 4*t.
Proof.
  destruct (Z.Even_or_Odd w) as [[k E]|[k E]]; subst w.
  - exists (2*k*k+k). ring.
  - exists (2*k*k+3*k+1). ring.
Qed.
Lemma divisible ka i : (3 <= ka)%nat -> (i <= i0K ka)%nat ->
  ((Cn (P0K ka) - GK ka i) mod 4 = 0)%N.
Proof.
  intros H I. apply N2Z.inj. rewrite N2Z.inj_mod, (o_YZ ka i H I), (o_sZ ka i H).
  destruct (even_prod (Z.of_N (WK ka))) as [t ->].
  change (Z.of_N 4) with 4. change (Z.of_N 0) with 0. unfold cz.
  set (v := 87 + 30 * (3 * Z.of_N (lK ka) + 1)).
  symmetry. apply (Z.mod_unique _ _ (t - 2*v*Z.of_N (WK ka)*Z.of_N (16 ^ N.of_nat i)
      - (10 * Z.of_N (lK ka) + 21 + v*Z.of_N (Ai i)))).
  - left. lia.
  - unfold v. ring.
Qed.
Lemma normal_E w : NF w -> Ew w = Z.of_N (Tv w).
Proof.
  intros H. induction H as [|x v F _ IH]; [reflexivity|].
  change (edg x * 4 ^ Z.of_nat (S (length v)) + Ew v =
    Z.of_N (tdg x * 4 ^ N.of_nat (S (length v)) + Tv v)).
  rewrite N2Z.inj_add, N2Z.inj_mul, N2Z.inj_pow, nat_N_Z, IH.
  destruct x; try discriminate; reflexivity.
Qed.
Definition strength ka i :=
  4 * cz (Z.of_N (lK ka)) * Z.of_N (WK ka) * Z.of_N (16 ^ N.of_nat i) -
  4 * Z.of_N (WK ka) + 2 * Z.of_N (sO ka i) - 8.
Lemma fresh_E ka i : (3 <= ka)%nat -> (i <= i0K ka)%nat ->
  length (fresh ka i) = PbK ka /\ Ew (fresh ka i) = strength ka i.
Proof.
  intros H I.
  destruct (chunk_num (P0K ka) (Cn (P0K ka) - GK ka i)
    ltac:(unfold P0K; lia) (divisible ka i H I) (o_lt ka i H I))
    as (_ & F & L & T & _).
  unfold fresh, Bk, wk, hk, Yk. rewrite (gk_GK ka H 0 i). cbn [Nat.add].
  split; [exact L|]. rewrite normal_E by exact F.
  apply (f_equal Z.of_N) in T. rewrite !N2Z.inj_add, !N2Z.inj_mul, p4_Zr, (WWZ ka H), (o_YZ ka i H I) in T.
  unfold strength. lia.
Qed.
Lemma extra_space ka i : (3 <= ka)%nat -> (i <= i0K ka)%nat ->
  4096 * ((3 * Z.of_N (lK ka) + 1) * Z.of_N (16 ^ N.of_nat i)) <= Z.of_N (WK ka).
Proof.
  intros H I. pose proof (Pb_val ka H) as B. pose proof (lK_lin ka H) as L.
  pose proof (lK_ge ka H) as G. unfold i0K in I.
  pose proof (Nat.Div0.mul_div_le ka 2).
  pose proof (W_sz ka H (S i) ltac:(lia)) as E.
  rewrite Nat2N.inj_succ, N.pow_succ_r' in E.
  rewrite <- (uZ ka H). lia.
Qed.
Lemma margin_spec l W E A q s :
  21 <= l -> 1 <= E -> 5*A+1=E -> q=23*l+5 ->
  4096*((3*l+1)*E) <= W -> s=40*l+84+cz l*A ->
  12*q <= 4*cz l*W*E - 4*W + 2*s - 8 /\
  4*cz l*W*E - 4*W + 2*s - 8 + 128*q + 10 <= W*W.
Proof.
  intros Hl He Ha Hq HW Hs. unfold cz in *.
  assert (T : 3*l+1 <= (3*l+1)*E) by nia.
  assert (U : (348+120*(3*l+1))*E <= 126*((3*l+1)*E)) by nia.
  assert (V : 1 <= (348+120*(3*l+1))*E) by nia.
  assert (B : 0 <= s <= W) by nia.
  replace (4*(348+120*(3*l+1))*W*E) with (4*((348+120*(3*l+1))*E)*W) by ring.
  assert (C : 4*((348+120*(3*l+1))*E)*W <= W*W) by nia.
  assert (D : 5 <= (348+120*(3*l+1))*E) by nia.
  split; nia.
Qed.
Theorem fresh_bounds ka i : (3 <= ka)%nat -> (i <= i0K ka)%nat ->
  12*Z.of_nat (PbK ka) <= strength ka i /\
  strength ka i + 128 * Z.of_nat (PbK ka) + 10 <= 3 * Z.of_nat (Lp (P0K ka)) + 1.
Proof.
  intros H I. rewrite Lp_Z, (WWZ ka H), Z.sub_add. unfold strength.
  apply margin_spec with (A:=Z.of_N (Ai i)); [exact (lZ ka H)|exact (o_E1 ka i H I)|
   exact (o_AE ka i H I)|pose proof (Pb_val ka H); lia|exact (extra_space ka i H I)|exact (o_sZ ka i H)].
Qed.
End lin3e196_balance.
