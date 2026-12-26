From BusyCoq Require TM.
From L3 Require lin3c1_cfast2 lin3d31_orbit lin3e16_turn lin3e19_cycle lin3m3_child lin3s11_train.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3e16_res lin3s7_blk lin3e0_fastphi lin3e19_can lin3e19_cert lin3e21_pass lin3e21_res.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Definition Vk (P : nat) (d G0 : N) (k : nat) : N := 4 * p4 (S P) - 8 - 2 * Yk P d G0 k.
Definition sdV (P : nat) (V : N) : N := lin3s11_train.sumLo (tl (digN V)) (S P) 0.
Fixpoint gkL (d g : N) (cnt : nat) : list N := match cnt with O => [] | S c => g :: gkL d (16 * g + d) c end.
Lemma gk_shift d g k : gk d (16 * g + d) k = 16 * gk d g k + d.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [gk]. rewrite IH. reflexivity. Qed.
Lemma gkL_nth d cnt : forall g k, (k < cnt)%nat -> nth k (gkL d g cnt) 0 = gk d g k.
Proof.
  induction cnt as [|c IH]; intros g k Hk; [lia|]. destruct k as [|k]; [reflexivity|].
  cbn [gkL nth]. rewrite IH by lia. apply gk_shift.
Qed.
Definition regG (P : nat) (C : N) (kc : Z) (g : N) : bool :=
  (Z.of_N (sdV P (4 * p4 (S P) - 8 - 2 * (C - g))) + 4 * Z.of_nat P + 12 =? kc)%Z.
Definition QhC (P : nat) (d : N) (cz : Z) (g : N) : Z := (29 * Z.of_N g + 2 * Z.of_N d + cz - 2 * 4 ^ Z.of_nat (S P))%Z.
Definition resB0 (P j k0 : nat) (d G0 : N) (n m : nat) : bool :=
  let cz := Cz P in let C := Z.to_N cz in let M := p4 (S j) in let Q0 := QhC P d cz G0 in
  Nat.leb 1 P && (0 <=? cz)%Z && (1 <=? G0) && ((15 * G0 + d) mod M =? 0) && (gk d G0 n <=? C)
  && (C - G0 <? 2 * p4 (S P)) && passB P j ((C - G0) mod M) && Nat.leb (S m) n
  && (0 <=? Q0)%Z && (2 * QhC P d cz (gk d G0 m) <=? 5 * 4 ^ Z.of_nat (S P))%Z
  && winB (S P) k0 j (Z.to_N Q0 mod M).
Definition regL (P : nat) (d G0 : N) (n : nat) (kc : Z) (cnt : nat) : bool :=
  let C := Cn P in let L := gkL d G0 cnt in forallb (fun k => regG P C kc (nth k L 0)) (seq 0 cnt).
Definition resB (P j k0 : nat) (d G0 : N) (n m : nat) (kc : Z) : bool :=
  resB0 P j k0 d G0 n m && regL P d G0 n kc (S (S m)).
Lemma resB0_parts P j k0 d G0 n m : resB0 P j k0 d G0 n m = true ->
  (1 <= P)%nat /\ (0 <= Cz P)%Z /\ 1 <= G0 /\ (15 * G0 + d) mod p4 (S j) = 0 /\ gk d G0 n <= Cn P /\
  Cn P - G0 < 2 * p4 (S P) /\ passB P j ((Cn P - G0) mod p4 (S j)) = true /\ (S m <= n)%nat /\
  (0 <= Qh P d G0 0)%Z /\ (2 * Qh P d G0 m <= 5 * 4 ^ Z.of_nat (S P))%Z /\
  winB (S P) k0 j (Z.to_N (Qh P d G0 0) mod p4 (S j)) = true.
Proof.
  intro H. unfold resB0 in H. cbv zeta in H. fold (Cn P) in H.
  repeat (apply andb_prop in H as [H ?]).
  match goal with
  | H1 : winB _ _ _ _ = true, H2 : (2 * _ <=? _)%Z = true, H3 : (0 <=? QhC _ _ _ _)%Z = true,
    H5 : Nat.leb (S m) n = true, H6 : passB _ _ _ = true, H7 : (_ <? _) = true, H8 : (gk d G0 n <=? _) = true,
    H9 : (_ mod _ =? 0) = true, H10 : (1 <=? G0) = true, H11 : (0 <=? Cz P)%Z = true |- _ =>
      rename H1 into A1, H2 into A2, H3 into A3, H5 into A5, H6 into A6, H7 into A7, H8 into A8,
             H9 into A9, H10 into A10, H11 into A11
  end.
  apply Nat.leb_le in H, A5. apply Z.leb_le in A2, A3, A11. apply N.leb_le in A8, A10. apply N.ltb_lt in A7.
  apply N.eqb_eq in A9.
  repeat split; assumption.
Qed.
Lemma regL_nth P d G0 n kc cnt : regL P d G0 n kc cnt = true ->
  forall k, (k < cnt)%nat -> (k <= n)%nat -> regG P (Cn P) kc (gk d G0 k) = true.
Proof.
  intros H k Hk Hn. unfold regL in H. cbv zeta in H. rewrite forallb_forall in H.
  specialize (H k ltac:(apply in_seq; lia)). rewrite gkL_nth in H by lia. exact H.
Qed.
Lemma deb_dsweep P : debB P = true ->
  dsweep (Vpl (S P)) tE = Some (enc (phiO P (2 * Lp P - 2)), tE, debc P).
Proof.
  intro H. destruct (debB_spec P H) as (Yd & Ed & EY).
  apply rts_eqb_eq in EY. rewrite lin3m3_child.VplN_eq in Ed. rewrite Ed, EY.
  rewrite lin3c1_cfast2.phiONW2_phiON, lin3e0_fastphi.LpF_eq, <- lin3d31_orbit.phiO_N.
  replace (N.to_nat (2 * LpN P - 2)) with (2 * Lp P - 2)%nat by (rewrite LpN_eq; lia). reflexivity.
Qed.
Section Chk.
Variables (P j k0 : nat) (d G0 : N) (n m : nat) (kc : Z).
Hypothesis HB : resB P j k0 d G0 n m kc = true.
Lemma resB_parts :
  (1 <= P)%nat /\ (0 <= Cz P)%Z /\ 1 <= G0 /\ (15 * G0 + d) mod p4 (S j) = 0 /\ gk d G0 n <= Cn P /\
  Cn P - G0 < 2 * p4 (S P) /\ passB P j ((Cn P - G0) mod p4 (S j)) = true /\ (S m <= n)%nat /\
  (forall k, (k <= S m)%nat -> regG P (Cn P) kc (gk d G0 k) = true) /\
  (0 <= Qh P d G0 0)%Z /\ (2 * Qh P d G0 m <= 5 * 4 ^ Z.of_nat (S P))%Z /\
  winB (S P) k0 j (Z.to_N (Qh P d G0 0) mod p4 (S j)) = true.
Proof.
  pose proof HB as H. unfold resB in H. apply andb_prop in H as [H0 HF].
  destruct (resB0_parts P j k0 d G0 n m H0) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11).
  repeat (split; [assumption|]). split; [|repeat split; assumption].
  intros k Hk. exact (regL_nth P d G0 n kc (S (S m)) HF k ltac:(lia) ltac:(lia)).
Qed.
Lemma regB_Reg k : (k <= S m)%nat -> Reg P d G0 kc k.
Proof.
  intro Hk. destruct resB_parts as (HP & HC & HG0 & Hdiv & Hmax & Hlt & Hwin & Hm & HF & _).
  specialize (HF k Hk). unfold regG in HF. apply Z.eqb_eq in HF. fold (Yk P d G0 k) in HF. fold (Vk P d G0 k) in HF.
  assert (Hkn : (k <= n)%nat) by lia.
  pose proof (Yk_mod P j d G0 n kc HP HC HG0 Hdiv Hmax Hlt Hwin k Hkn) as EM.
  assert (H4 : Yk P d G0 k mod 4 = 0) by (apply (passB_mod4 P j); rewrite EM; exact Hwin).
  pose proof (gk_le P j d G0 n kc HP HC HG0 Hdiv Hmax Hlt Hwin 0 k ltac:(lia)) as Hge. cbn [gk] in Hge.
  assert (HY : Yk P d G0 k < 2 * p4 (S P)) by (unfold Yk; clear - Hge Hlt; lia).
  assert (E : sD (Bk P d G0 k) = sdV P (Vk P d G0 k)).
  { unfold Bk, hk, wk. rewrite (chB_low P _ HP H4 HY). fold (Vk P d G0 k).
    unfold sdV. rewrite lin3s11_train.sumLo_eq, lin3s11_train.sD_lowW. apply N.add_0_l. }
  unfold Reg. rewrite E. exact HF.
Qed.
Theorem resB_loop c l0 R :
  dsweep (Vpl (S P)) tE = Some (enc (phiO P (2 * Lp P - 2)), tE, c) ->
  cfgR l0 2 (enc (phiO P (2 * Lp P - 2))) (memR P c (map (fun k => N.to_nat (gk d G0 k)) (rev (seq 0 (S n)))) R) -[tm]->*
  cfgR (resN l0 (map (fun k => (nk P d G0 k, Wk P d G0 k)) (seq 0 (S n)))) 2 (enc (phiO P (2 * Lp P - 2))) R.
Proof.
  destruct resB_parts as (HP & HC & HG0 & Hdiv & Hmax & Hlt & Hwin & _).
  exact (res_loop P j d G0 n kc HP HC HG0 Hdiv Hmax Hlt Hwin c l0 R).
Qed.
Theorem resB_loop_deb l0 R : debB P = true ->
  cfgR l0 2 (enc (phiO P (2 * Lp P - 2))) (memR P (debc P) (map (fun k => N.to_nat (gk d G0 k)) (rev (seq 0 (S n)))) R) -[tm]->*
  cfgR (resN l0 (map (fun k => (nk P d G0 k, Wk P d G0 k)) (seq 0 (S n)))) 2 (enc (phiO P (2 * Lp P - 2))) R.
Proof. intro H. exact (resB_loop (debc P) l0 R (deb_dsweep P H)). Qed.
Theorem resB_e19 a : (a <= m)%nat ->
  lin3e16_turn.Chunk P (kpZ P kc) kc (Wk P d G0 a) (rk P d G0 a) (nk P d G0 a) /\
  lin3e16_turn.Chunk P (kpZ P kc) kc (Wk P d G0 (S a)) (rk P d G0 (S a)) (nk P d G0 (S a)) /\
  (Z.of_nat (rk P d G0 (S a)) = 16 * Z.of_nat (rk P d G0 a) + c1Z P d kc)%Z /\
  (0 <= lin3e19_cycle.qY P (c1Z P d kc) (kpZ P kc) kc (rk P d G0 a))%Z /\
  (lin3e19_cycle.qY P (c1Z P d kc) (kpZ P kc) kc (rk P d G0 a) <= 5 * 4 ^ Z.of_nat (S P))%Z /\
  winB (S P) k0 j (Z.to_N (lin3e19_cycle.qY P (c1Z P d kc) (kpZ P kc) kc (rk P d G0 a) / 2) mod 4 ^ N.of_nat (S j)) = true /\
  ((2 <= a)%nat -> Z.of_nat (rk P d G0 a) = 256 * Z.of_nat (rk P d G0 (a - 2)) + 17 * c1Z P d kc)%Z /\
  ((4 <= a)%nat -> Z.of_nat (rk P d G0 (a - 2)) = 256 * Z.of_nat (rk P d G0 (a - 4)) + 17 * c1Z P d kc)%Z.
Proof.
  destruct resB_parts as (HP & HC & HG0 & Hdiv & Hmax & Hlt & Hwin & Hm & _ & Hq0 & Hq5 & HwB).
  exact (res_e19 P j d G0 n kc HP HC HG0 Hdiv Hmax Hlt Hwin k0 m Hm regB_Reg Hq0 Hq5 HwB a).
Qed.
End Chk.
