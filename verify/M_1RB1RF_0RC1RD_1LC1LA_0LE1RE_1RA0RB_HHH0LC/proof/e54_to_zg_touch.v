(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import c0_to_c0_closure c1_to_e25_sim c2_to_c9_glue c3_to_d28_climb e12_to_e17_bval e48_to_e88_norm e82_to_e90_run e86_to_e90_vfin
 e90_dig_to_inv e90_endd_to_res.
From L3 Require lin3e51_wakef lin3e93_hd0.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e54_wake0.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3d26_debris lin3c2_coll lin3d25_train lin3e50_btrain lin3e51_blife
 lin3e51_wake.
Lemma c_contact7z : forall l r, l {{B}}> [1;1;1;1;1;1;1;0] *> r -[tm]->* l <* <[1;1;0;1;1;0;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma contact7z l K Y r :
  CBr l K [] ([S1]^^7%nat *> rs (T1 :: Y) r) -[tm]->* CBr (base (ls l (2%nat :: K)) 2%nat) [3%nat] Y r.
Proof.
  eapply evstep_trans; [|apply st_T1r].
  unfold CBr, base. cbn [rs rc ls lpow Str_app app].
  exact (c_contact7z (ls l K) ([S1;S1;S1] *> rs Y r)).
Qed.
Local Open Scope nat_scope.
Theorem Blife0 p Y : 1 <= p -> Tp :: T1 :: Y = enc (phiO p (2 * Lp p - 1)) ->
  forall l K N g r, N + rl (Tp :: T1 :: Y) = 8 * Lp p + 4 * p + 12 ->
  CBr l K [] ([S1]^^7 *> rs (T1 :: Y) ([S0]^^(N + g) *> r)) -[tm]->*
  CHr l (dstk p ++ 2 :: K) [T1] ([S1] *> [S0]^^g *> r).
Proof.
  intros Hp EY l K N g r HN. pose proof (Lp_pos p) as HL.
  destruct (conjO p (2 * Lp p - 1) tE (or_introl eq_refl) ltac:(lia)) as [c Hc].
  replace (2 * Lp p - 1 - 1) with (2 * Lp p - 2) in Hc by lia.
  pose proof (roundT_cells _ _ _ _ _ Hc) as C1. cbn [tlen tc length] in C1. rewrite <- EY in C1, Hc.
  pose proof (clO_le p (2 * Lp p - 2)) as BD. pose proof (Lp_ge p) as HG. unfold clO in BD.
  set (D := N - c).
  assert (EN : N = c + D) by (unfold D; lia).
  eapply evstep_trans; [apply contact7z|].
  rewrite EN, <- Nat.add_assoc, zeros_add.
  eapply evstep_trans; [exact (after_gadget (base (ls l (2 :: K)) 2) Y tE _ tE c ([S0]^^(D + g) *> r) Hc)|].
  eapply evstep_trans; [exact (Bdesc p Hp (ls l (2 :: K)) D g r ltac:(unfold clO, D; lia))|].
  unfold CHr. rewrite ls_app'. apply evstep_refl.
Qed.
Section WK0.
Variables (p : nat) (Y : list rt).
Hypothesis Hp : 1 <= p.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO p (2 * Lp p - 1)).
Variables (N g : nat).
Hypothesis HN : N + rl (Tp :: T1 :: Y) = 8 * Lp p + 4 * p + 12.
Lemma life_walk0 D l m r : D <> [] ->
  CBr (base l m) (stk D) [] ([S1]^^7 *> rs (T1 :: Y) ([S0]^^(N + g) *> r)) -[tm]->*
  cfgR l m (enc (inc_head (D ++ [0]))) ([S0]^^(6 * Lp p) *> trainR (dts p) (Db *> [S0]^^g *> r)).
Proof.
  intro HD.
  eapply evstep_trans; [exact (Blife0 p Y Hp EY (base l m) (stk D) N g r HN)|].
  assert (HW : walk (dstk p ++ 2 :: stk D) [T1] = Some (enc (inc_head (D ++ [0])) ++ wtl p)).
  { rewrite walk_app, walk_dstk. change (2 :: stk D) with ((0 + 2) :: stk D). rewrite <- stk_snoc.
    rewrite walk_stk by (try reflexivity; intro Hn; apply app_eq_nil in Hn; destruct Hn; discriminate). reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ HW (ex_intro _ [] (or_introl eq_refl)))|].
  unfold cfgR, CHr. rewrite rs_app, rs_wtl. apply evstep_refl.
Qed.
End WK0.
End lin3e54_wake0.

Module lin3e66_t1w.
Import lin3r_rules lin3r_round lin3t_round.
Lemma tail_erase : forall l r, l {{B}}> [1;0] *> r -[tm]->* l <* [0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma ep_two : forall l r, l <* <[0;0] {{C}}> [1;0;0;0;1;1;1;0;0;0;0;0;0] *> r -[tm]->* l {{C}}> [1;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Theorem two_die l K t r :
  cfgR (ls l K) t [Tp; T1] (tc tE *> [0]^^6 *> r) -[tm]->* CHr l K (repeat Tp t ++ [Tp; Tp; Tp; Tp; Tp; T1; T0]) (tc t1 *> r).
Proof.
  eapply evstep_trans; [exact (ep_two (ls l K <* [1]^^t) r)|].
  eapply evstep_trans; [exact (desc t (ls l K) ([0;0;0;0;0;0;1;1;1;1;1;1;1] *> r))|].
  unfold CHr. rewrite rs_repP. apply evstep_refl.
Qed.
Local Open Scope nat_scope.
End lin3e66_t1w.

Module lin3zg_touch.
(* A register touches any object, for every residue g of the blank in front of it.
   Touches T aft obj beh N : one touch of the object: the digits become `aft`, N blanks and `beh` stand behind.   Down aft o1 o2 u M : what `aft` does to the two sums (the first sum 2 snd + u) and to the potential.
   touch_core_hd, touch_core_nil : from these two the register law, one head digit or none.
   Wakes o beh N : the object woken behind c = 0 or 1 blanks;  touch_wakes : then it is touched at every residue g <= 3 (aftE).
   touchE_hd, touchE_nil : the four laws on the side tE, frozen words, V words and words with a one behind are instances.
   frozen_wakes : the frozen word wakes.
   Dies, touch_dies, down1, touch1_hd, touch1_nil : the same on the side t1 at the residues 1 and 3 (g = 1 + 2 c), where the object dies in one life of the small register. *)
Import Lia Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3e50_btrain lin3e15_psi lin3e17_any
 lin3e82_tok lin3e82_word lin3e88_dec lin3c2_coll lin3e51_blife lin3e51_wake lin3e51_wakef lin3e54_wake0 lin3e66_t1w lin3e90_dig lin3e90_inv
 lin3e90_pair lin3e90_v1 lin3e90_endd lin3e93_hd0 List Arith NArith ZArith Bool ListNotations.
Local Open Scope nat_scope.
Definition Touches (T : tailT) (aft : list nat -> list nat) (obj beh : side -> side) (N : nat) : Prop := forall D K l n r, K <> [] -> sweepE [3] (enc D) = End (stkL (0 :: K)) ->
  cfgR l n (enc (2 :: D)) (tc T *> obj r) -[tm]->+ cfgR l (3 + n) (enc (2 :: aft K)) (tc T *> [S0]^^N *> beh r).
Definition Down (aft : list nat -> list nat) (o1 o2 u : Z) (M : nat -> nat) : Prop := forall K P, K <> [] -> length K <= 2 * P + 1 -> AK (0 :: K) ->
  (o1 <= fst (st (0%nat :: K)))%Z -> (o2 <= snd (st (0%nat :: K)))%Z -> potD 1 (rev (0 :: K)) <= P ->
  Inv (aft K) /\ fs (aft K) = (2 * snd (st (0%nat :: K)) + u)%Z /\ length (aft K) = length K + 2 /\ potD 1 (aft K) <= M P.
Section Core.
Variables (T : tailT) (aft : list nat -> list nat) (o1 o2 u : Z) (M : nat -> nat) (obj beh : side -> side) (N : nat).
Hypothesis HT : T = tE \/ T = t1.
Hypothesis DN : Down aft o1 o2 u M.
Hypothesis Hu : (2 * o2 + u <= 6)%Z.
Hypothesis TOUCH : Touches T aft obj beh N.
Theorem touch_core_hd h X : h <= 1 -> (0 <= Ew X)%Z -> (2 * o1 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (M (length X)) + 1) + 12 * Z.of_nat (length X) + (16 - 2 * u) <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (M (length X) + 1) + 12 * length X + 12 <= N ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * Eh [h] X + (2 * u - 4) + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (M (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc T *> obj r) -[tm]->+ cfgR l (3 * k + n) (regP [] Z) (tc T *> [S0]^^(N - c) *> beh r).
Proof.
  intros Hh HE HO HS HR. destruct (hd1_string h X Hh HE) as (S1 & S2 & S3 & S4). pose proof (p4pos (length X)) as HP4.
  rewrite app_assoc in S1, S2, S3, S4.
  destruct (preP_core ([h] ++ dg X) (length X) T S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X + 1) by (rewrite B3, length_app, dg_len; cbn [length]; lia).
  assert (NE : K2 <> []) by (intros ->; cbn [length] in LK; lia).
  destruct (DN K2 (length X) NE ltac:(clear - LK;lia) B1 ltac:(h01 h; (clear - HO S3;lia)) ltac:(h01 h; (clear - B3 HS Hu LK S4;lia)) B4) as (I1 & I2 & I4 & I3).
  destruct (finish T [] (aft K2) (M (length X)) (1 + length X) HT eq_refl I1 I3 ltac:(clear - I4 LK;lia) ltac:(clear;lia) ltac:(h01 h; (clear - HS I2 S4;lia))) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), cf. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; (clear - A4 I2 S3 S4;lia)|]. split; [lia|].
  intros l n r. change (regP [h] X) with (enc (2 :: ([h] ++ dg X) ++ [0])). eapply evstep_progress_trans; [apply R1|].
  eapply progress_evstep_trans; [exact (TOUCH D' K2 l (3 * j + n) r NE B6)|].
  replace N with (cf + (N - cf)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) _).
Qed.
Theorem touch_core_nil X : 1 <= length X -> (0 <= Ew X)%Z -> (2 * o1 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (M (length X)) + 1) + 32 * Z.of_nat (length X) + (12 - 2 * u) <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (M (length X) + 1) + 32 * length X + 8 <= N ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * Eh [] X + (2 * u - 4) + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (M (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc T *> obj r) -[tm]->+ cfgR l (3 * k + n) (regP [h] Z) (tc T *> [S0]^^(N - c) *> beh r).
Proof.
  intros LX HE HO HS HR. pose proof (Inv_dg0 X HE) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  pose proof (p4pos (length X)) as HP4.
  destruct (preP_core (dg X) (length X) T S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X) by (rewrite B3, dg_len; lia).
  assert (NE : K2 <> []) by (intros ->; cbn [length] in LK; lia).
  destruct (DN K2 (length X) NE ltac:(lia) B1 ltac:(lia) ltac:(lia) B4) as (I1 & I2 & I4 & I3).
  destruct (finish2c T (aft K2) (M (length X)) (length X) HT I1 I3 ltac:(clear - I4 LK;lia) LX ltac:(clear - HS I2 S4;lia)) as (h & Z & k & cf & Hh & A1 & A2 & A3 & A4 & A5 & R).
  exists h, Z, (k + 1 + j), cf. split; [exact Hh|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; (clear - A4 I2 S3 S4;lia)|]. split; [lia|].
  intros l n r. change (regP [] X) with (enc (2 :: dg X ++ [0])). eapply evstep_progress_trans; [apply R1|].
  eapply progress_evstep_trans; [exact (TOUCH D' K2 l (3 * j + n) r NE B6)|].
  replace N with (cf + (N - cf)) at 1 by (clear - A5 HR;lia). rewrite zsplit.
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) _).
Qed.
End Core.
(* the side tE: the blank g = c or 2 + c *)
Definition aftE (g : nat) (K : list nat) : list nat := match g with
  | 0 | 1 => rev (0 :: K) ++ [g]
  | S (S c) => match K with [] => [] | b :: K3 => rev K3 ++ [S b; 1; c] end end.
Definition mE (g q : nat) : nat := match g with 0 => 2 * (2 * q + 1) * q | _ => 2 * (2 * q + 1) * (q + 1) + 4 * q * q + 4 * q + 8 end.
Definition oE (g : nat) : Z := match g with 0 | 1 => 0 | _ => 4 end.
Lemma down_lo c : c <= 1 -> Down (aftE c) 0 0 (Z.of_nat c) (mE c).
Proof.
  intros Hc K2 P NE LK HA H1 _ HP. assert (EA : aftE c K2 = rev (0 :: K2) ++ [c]) by (destruct c as [|[|c]]; [reflexivity|reflexivity|lia]). rewrite EA.
  assert (HF : hf c = 0%Z) by (destruct c as [|[|c]]; [reflexivity|reflexivity|lia]).
  assert (HJ : J (0 :: K2) [c]) by (split; [exact HA|cbn [AD]; rewrite HF; split; [exact H1|exact I]]).
  destruct (J_unzip _ _ HJ) as [I1 I2]. split; [exact I1|]. split; [|split].
  - unfold fs. rewrite I2. destruct (st (0 :: K2)) as [s t]. cbn [stD]. unfold step. cbn [fst snd]. lia.
  - rewrite length_app, length_rev. cbn [length]. lia.
  - change (rev (0 :: K2) ++ [c]) with (rev (c :: 0 :: K2)). rewrite pot_zip1. rewrite pot_zip1 in HP. cbn [potK negb length] in *.
    pose proof (potK_exs K2 true) as Q1. pose proof (exs_potK K2 false) as Q2.
    assert (Q3 : 2 * length K2 * exs K2 <= 2 * (2 * P + 1) * P) by (apply Nat.mul_le_mono; lia).
    destruct c as [|[|c]]; [| |lia]; cbn [mE Nat.sub]; nia.
Qed.
Lemma down_hi c : c <= 1 -> Down (aftE (2 + c)) 4 0 (Z.of_nat (2 + c)) (mE (2 + c)).
Proof.
  intros Hc [|b K3] P NE LK; [congruence|]. cbn [aftE Nat.add]. cbn [length] in LK.
  cbn [AK st]. intros (_ & HB & HA). destruct (st K3) as [s t] eqn:ES. unfold step in *. cbn [fst snd] in *. intros H1 H2 HP.
  pose proof (hf_spec b). pose proof (hf_spec (S b)). assert (HF : hf c = 0%Z) by (destruct c as [|[|c]]; [reflexivity|reflexivity|lia]).
  assert (HJ : J (S b :: K3) [1; c]).
  { split; [cbn [AK]; rewrite ES; cbn [fst]; split; [lia|exact HA]|]. cbn [st]. rewrite ES. cbn [AD]. unfold step.
    rewrite HF. change (hf 1) with 0%Z. cbn [fst snd]. repeat split; lia. }
  destruct (J_unzip _ _ HJ) as [I1 I2].
  assert (EL : rev (S b :: K3) ++ [1; c] = rev K3 ++ [S b; 1; c]) by (cbn [rev]; rewrite <- app_assoc; reflexivity).
  rewrite EL in I1, I2. split; [exact I1|]. split; [|split].
  - unfold fs. rewrite I2. cbn [st]. rewrite ES. cbn [stD]. unfold step. cbn [fst snd]. lia.
  - rewrite length_app, length_rev. cbn [length]. lia.
  - replace (rev K3 ++ [S b; 1; c]) with (rev (c :: 1 :: S b :: K3)) by (cbn [rev]; rewrite <- !app_assoc; reflexivity).
    rewrite pot_zip1. rewrite pot_zip1 in HP. cbn [potK negb length Nat.sub] in *.
    pose proof (potK_exs K3 false) as Q1. pose proof (exs_potK K3 true) as Q2.
    assert (Q3 : 2 * length K3 * exs K3 <= 2 * (2 * P) * P) by (apply Nat.mul_le_mono; lia).
    assert (Q4 : 2 * S (length K3) * (b - 0) <= 2 * (2 * P + 1) * (P + 1)) by (apply Nat.mul_le_mono; lia).
    destruct c as [|[|c]]; [| |(clear - Hc;lia)]; cbn [mE Nat.add Nat.sub]; (clear - H0 HP LK Q1 Q2 Q3 Q4;nia).
Qed.
Lemma downE g : g <= 3 -> Down (aftE g) (oE g) 0 (Z.of_nat g) (mE g).
Proof. intro Hg. destruct g as [|[|[|[|g]]]]; [apply (down_lo 0)|apply (down_lo 1)|apply (down_hi 0)|apply (down_hi 1)|]; lia. Qed.
Section Side.
Variables (g : nat) (obj beh : side -> side) (N : nat).
Hypothesis Hg : g <= 3.
Hypothesis TOUCH : Touches tE (aftE g) obj beh N.
Theorem touchE_hd h X : h <= 1 -> (2 * oE g <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mE g (length X)) + 1) + 12 * Z.of_nat (length X) + (16 - 2 * Z.of_nat g) <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mE g (length X) + 1) + 12 * length X + 12 <= N ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * (Eh [h] X - Z.of_nat g) - 4 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mE g (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> obj r) -[tm]->* cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(N - c) *> beh r).
Proof.
  intros Hh HE HS HR. assert (HO : (0 <= oE g)%Z) by (destruct g as [|[|g']]; cbn [oE]; lia).
  destruct (touch_core_hd tE (aftE g) (oE g) 0 (Z.of_nat g) (mE g) obj beh N (or_introl eq_refl) (downE g Hg) ltac:(lia) TOUCH h X Hh ltac:(lia) HE HS HR) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, k, c. repeat (split; [first [assumption|lia]|]). intros. apply progress_evstep, R.
Qed.
Theorem touchE_nil X : 1 <= length X -> (2 * oE g <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mE g (length X)) + 1) + 32 * Z.of_nat (length X) + (12 - 2 * Z.of_nat g) <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mE g (length X) + 1) + 32 * length X + 8 <= N ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * (Eh [] X - Z.of_nat g) - 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mE g (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc tE *> obj r) -[tm]->* cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(N - c) *> beh r).
Proof.
  intros LX HE HS HR. assert (HO : (0 <= oE g)%Z) by (destruct g as [|[|g']]; cbn [oE]; lia).
  destruct (touch_core_nil tE (aftE g) (oE g) 0 (Z.of_nat g) (mE g) obj beh N (or_introl eq_refl) (downE g Hg) ltac:(lia) TOUCH X LX ltac:(lia) HE HS HR) as (h & Z & k & c & A0 & A1 & A2 & A3 & A4 & A5 & R).
  exists h, Z, k, c. repeat (split; [first [assumption|lia]|]). intros. apply progress_evstep, R.
Qed.
End Side.
(* residue 0, where the step is a real one *)
Section Zero.
Variables (obj beh : side -> side) (N : nat).
Hypothesis TOUCH : Touches tE (aftE 0) obj beh N.
Theorem touch0_hd h X : h <= 1 -> (0 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mE 0 (length X)) + 1) + 12 * Z.of_nat (length X) + 16 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mE 0 (length X) + 1) + 12 * length X + 12 <= N ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * Eh [h] X - 4 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mE 0 (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> obj r) -[tm]->+ cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(N - c) *> beh r).
Proof. intros Hh HE. exact (touch_core_hd tE (aftE 0) 0 0 0 (mE 0) obj beh N (or_introl eq_refl) (down_lo 0 (Nat.le_0_l 1)) ltac:(lia) TOUCH h X Hh HE HE). Qed.
Theorem touch0_nil X : 1 <= length X -> (0 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mE 0 (length X)) + 1) + 32 * Z.of_nat (length X) + 12 <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mE 0 (length X) + 1) + 32 * length X + 8 <= N ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * Eh [] X - 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mE 0 (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc tE *> obj r) -[tm]->+ cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(N - c) *> beh r).
Proof. intros LX HE. exact (touch_core_nil tE (aftE 0) 0 0 0 (mE 0) obj beh N (or_introl eq_refl) (down_lo 0 (Nat.le_0_l 1)) ltac:(lia) TOUCH X LX HE HE). Qed.
End Zero.
(* an object that wakes behind 0 or 1 blanks is touched at every residue *)
Definition Wakes (Y : list rt) (far beh : side -> side) (N : nat) : Prop := forall c D l m r, c <= 1 -> D <> [] ->
  CBr (base l m) (stk D) [] ([S0]^^c *> [S1]^^7 *> rs (T1 :: Y) (far r)) -[tm]->* cfgR l m (enc (inc_head (D ++ [c]))) ([S0]^^N *> beh r).
Lemma touch_wakes g Y far beh N : g <= 3 -> Wakes Y far beh N -> Touches tE (aftE g) (fun r => [S0]^^g *> [S1]^^7 *> rs (T1 :: Y) (far r)) beh N.
Proof.
  intros Hg W D K l n r NE HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|].
  assert (C : g <= 1 \/ exists c, g = 2 + c /\ c <= 1) by (destruct (le_lt_dec g 1); [left; assumption|right; exists (g - 2); lia]).
  destruct C as [C|(c & -> & C)].
  - rewrite stkL_stk. eapply evstep_trans; [apply (W g (1 :: rev (0 :: K)) l (3 + n) r C); discriminate|].
    replace (aftE g K) with (rev (0 :: K) ++ [g]) by (destruct g as [|[|g']]; [reflexivity|reflexivity|lia]). apply evstep_refl.
  - destruct K as [|b K3]; [congruence|]. cbn [aftE Nat.add].
    change (stkL (0 :: b :: K3)) with (2 :: (2 + b) :: stkL K3).
    change (tc tE *> [S0]^^(S (S c)) *> [S1]^^7 *> rs (T1 :: Y) (far r)) with ([S0; S0] *> [S0]^^c *> [S1]^^7 *> rs (T1 :: Y) (far r)).
    eapply evstep_trans; [apply st_merge_end|].
    change (3 :: S (2 + b) :: stkL K3) with (stkL (1 :: S b :: K3)). rewrite stkL_stk.
    eapply evstep_trans; [apply (W c (1 :: rev (1 :: S b :: K3)) l (3 + n) r C); discriminate|].
    replace (inc_head ((1 :: rev (1 :: S b :: K3)) ++ [c])) with (2 :: rev K3 ++ [S b; 1; c])
      by (cbn [inc_head app rev]; rewrite <- !app_assoc; reflexivity).
    apply evstep_refl.
Qed.
Lemma frozen_wakes p N g : 1 <= p -> N + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12 ->
  Wakes (fzr p) (fun r => [S0]^^(N + g) *> r) (fun r => trainR (dts p) (Db *> [S0]^^g *> r)) (6 * Lp p).
Proof.
  intros Hp HN [|[|c]] D l m r Hc HD; [exact (life_walk0 p (fzr p) Hp (fzr_eq p) N g HN D l m r HD)|exact (life_walk p (fzr p) Hp (fzr_eq p) N g HN D l m r HD)|lia].
Qed.
(* the side t1, g = 1 + 2 c *)
Definition Dies (Y : list rt) (far beh : side -> side) (N : nat) : Prop := forall L r,
  CBr L [] [] ([S0] *> [S1]^^7 *> rs (T1 :: Y) (far r)) -[tm]->* CHr L [] (enc [2]) ([S0]^^N *> beh r).
Lemma frozen_dies p N g : 1 <= p -> N + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12 ->
  Dies (fzr p) (fun r => [S0]^^(N + g) *> r) (fun r => trainR (dts p) (Db *> [S0]^^g *> r)) (6 * Lp p).
Proof.
  intros Hp HN L r. eapply evstep_trans; [exact (Blife p (fzr p) Hp (fzr_eq p) L [] N g r HN)|].
  assert (HW : walk (dstk p ++ [3]) [T1] = Some (enc [2] ++ wtl p)) by (rewrite walk_app, walk_dstk; reflexivity).
  eapply evstep_trans; [exact (walk_soundr _ _ _ _ _ HW (ex_intro _ [] (or_introl eq_refl)))|].
  unfold CHr. rewrite rs_app, rs_wtl. apply evstep_refl.
Qed.
Definition aft1 (c : nat) (K : list nat) : list nat := match K with [] => [] | b :: K3 => rev K3 ++ [c + b; 7 + c; 0] end.
Lemma stack_dies c Y far beh N D l m r : c <= 1 -> 6 <= N -> Dies Y far beh N -> D <> [] ->
  CBr (base l m) (2 + c :: stk D) [] ([S1] *> [S0] *> [S1]^^7 *> rs (T1 :: Y) (far r)) -[tm]->* cfgR l m (enc (inc_head D ++ [7 + c; 0])) (tc t1 *> [S0]^^(N - 6) *> beh r).
Proof.
  intros Hc HN W HD. unfold CBr. cbn [rs].
  change ([S1] *> [S0] *> [S1]^^7 *> rs (T1 :: Y) (far r)) with ([S1;S0] *> [S1]^^7 *> rs (T1 :: Y) (far r)).
  eapply evstep_trans; [apply tail_erase|].
  eapply evstep_trans; [exact (W (ls (base l m) (2 + c :: stk D) <* [S0]) r)|].
  assert (E1 : CHr (ls (base l m) (2 + c :: stk D) <* [S0]) [] (enc [2]) ([S0]^^N *> beh r) = cfgR (ls (base l m) (stk D)) (2 + c) (enc [2]) ([S0]^^6 *> [S0]^^(N - 6) *> beh r)).
  { unfold cfgR, CHr. rewrite <- zsplit. replace (6 + (N - 6)) with N by lia. reflexivity. }
  rewrite E1. eapply evstep_trans; [exact (two_die (base l m) (stk D) (2 + c) _)|].
  assert (HW2 : walk (stk D) (repeat Tp (2 + c) ++ [Tp; Tp; Tp; Tp; Tp; T1; T0]) = Some (enc (inc_head D) ++ repeat Tp (6 + c) ++ [T1; T0])).
  { destruct c as [|[|c]]; [| |lia]; rewrite walk_stk by (try reflexivity; exact HD); reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ HW2 (ex_intro _ _ (or_intror eq_refl)))|].
  replace (enc (inc_head D ++ [7 + c; 0])) with (enc (inc_head D) ++ repeat Tp (6 + c) ++ [T1; T0])
    by (rewrite !enc_app; destruct c as [|[|c]]; [reflexivity|reflexivity|lia]).
  apply evstep_refl.
Qed.
Lemma touch_dies c Y far beh N : c <= 1 -> 6 <= N -> Dies Y far beh N -> Touches t1 (aft1 c) (fun r => [S0]^^(1 + 2 * c) *> [S1]^^7 *> rs (T1 :: Y) (far r)) beh (N - 6).
Proof.
  intros Hc HN W D [|b K3] l n r NE HS; [congruence|]. change (enc (2 :: D)) with (Tp :: T1 :: enc D). cbn [aft1].
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|].
  destruct c as [|[|c]]; [| |lia].
  - change (stkL (0 :: b :: K3)) with (2 :: stkL (b :: K3)). rewrite stkL_stk.
    eapply evstep_trans; [apply (stack_dies 0 Y far beh N (1 :: rev (b :: K3)) l (3 + n) r Hc HN W); discriminate|].
    replace (inc_head (1 :: rev (b :: K3)) ++ [7 + 0; 0]) with (2 :: rev K3 ++ [0 + b; 7 + 0; 0]) by (cbn [inc_head app rev]; rewrite <- !app_assoc; reflexivity).
    apply evstep_refl.
  - change (stkL (0 :: b :: K3)) with (2 :: (2 + b) :: stkL K3).
    change (tc t1 *> [S0]^^(1 + 2 * 1) *> [S1]^^7 *> rs (T1 :: Y) (far r)) with ([S1;S0;S0] *> [S0] *> [S1]^^7 *> rs (T1 :: Y) (far r)).
    eapply evstep_trans; [apply st_merge1|].
    change (3 :: S (2 + b) :: stkL K3) with (3 :: stkL (S b :: K3)). rewrite stkL_stk.
    eapply evstep_trans; [apply (stack_dies 1 Y far beh N (1 :: rev (S b :: K3)) l (3 + n) r Hc HN W); discriminate|].
    replace (inc_head (1 :: rev (S b :: K3)) ++ [7 + 1; 0]) with (2 :: rev K3 ++ [1 + b; 7 + 1; 0]) by (cbn [inc_head app rev]; rewrite <- !app_assoc; reflexivity).
    apply evstep_refl.
Qed.
Lemma down1 c : c <= 1 -> Down (aft1 c) 4 7 (2 * Z.of_nat c - 14) (mE 1).
Proof.
  intros Hc [|b K3] P NE LK; [congruence|]. cbn [aft1]. cbn [length] in LK.
  cbn [AK st]. intros (_ & HB & HA). destruct (st K3) as [s t] eqn:ES. unfold step in *. cbn [fst snd] in *. intros H1 H2 HP.
  pose proof (hf_spec b). pose proof (hf_spec (S b)).
  assert (HJ : J K3 [c + b; 7 + c; 0]).
  { split; [exact HA|]. rewrite ES. cbn [AD]. unfold step. change (hf 0) with 0%Z. destruct c as [|[|c]]; [change (hf (7 + 0)) with 3%Z|change (hf (7 + 1)) with 4%Z|lia]; cbn [Nat.add fst snd]; repeat split; lia. }
  destruct (J_unzip _ _ HJ) as [I1 I2]. split; [exact I1|]. split; [|split].
  - unfold fs. rewrite I2, ES. cbn [stD]. unfold step. destruct c as [|[|c]]; [change (hf (7 + 0)) with 3%Z|change (hf (7 + 1)) with 4%Z|lia]; cbn [Nat.add fst snd]; lia.
  - rewrite length_app, length_rev. cbn [length]. lia.
  - replace (rev K3 ++ [c + b; 7 + c; 0]) with (rev (0 :: 7 + c :: c + b :: K3)) by (cbn [rev]; rewrite <- !app_assoc; reflexivity).
    rewrite pot_zip1. rewrite pot_zip1 in HP. cbn [potK negb length Nat.sub] in *.
    pose proof (potK_exs K3 false) as Q1. pose proof (exs_potK K3 true) as Q2.
    assert (Q3 : 2 * length K3 * exs K3 <= 2 * (2 * P) * P) by (apply Nat.mul_le_mono; lia).
    assert (Q4 : 2 * S (length K3) * (c + b - 1) <= 2 * (2 * P + 1) * (P + 1)) by (apply Nat.mul_le_mono; lia).
    destruct c as [|[|c]]; [| |lia]; cbn [mE Nat.add Nat.sub] in *; nia.
Qed.
Section Side1.
Variables (c : nat) (Y : list rt) (far beh : side -> side) (N : nat).
Hypothesis Hc : c <= 1.
Hypothesis W : Dies Y far beh N.
Local Notation g := (1 + 2 * c).
Theorem touch1_hd h X : h <= 1 -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mE 1 (length X)) + 1) + 12 * Z.of_nat (length X) + (44 - 4 * Z.of_nat c) <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mE 1 (length X) + 1) + 12 * length X + 18 <= N ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * (Eh [h] X - Z.of_nat g) - 34 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mE 1 (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> [S0]^^g *> [S1]^^7 *> rs (T1 :: Y) (far r)) -[tm]->* cfgR l (3 * k + n) (regP [] Z) (tc t1 *> [S0]^^(N - 6 - c) *> beh r).
Proof.
  intros Hh HE HS HR.
  destruct (touch_core_hd t1 (aft1 c) 4 7 (2 * Z.of_nat c - 14) (mE 1) _ beh (N - 6) (or_intror eq_refl) (down1 c Hc) ltac:(lia) (touch_dies c Y far beh N Hc ltac:(lia) W) h X Hh ltac:(lia) HE ltac:(lia) ltac:(lia))
    as (Z & k & c1 & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, k, c1. repeat (split; [first [assumption|lia]|]). intros. apply progress_evstep, R.
Qed.
Theorem touch1_nil X : 1 <= length X -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mE 1 (length X)) + 1) + 32 * Z.of_nat (length X) + (40 - 4 * Z.of_nat c) <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mE 1 (length X) + 1) + 32 * length X + 14 <= N ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * (Eh [] X - Z.of_nat g) - 34 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mE 1 (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc t1 *> [S0]^^g *> [S1]^^7 *> rs (T1 :: Y) (far r)) -[tm]->* cfgR l (3 * k + n) (regP [h] Z) (tc t1 *> [S0]^^(N - 6 - c) *> beh r).
Proof.
  intros LX HE HS HR.
  destruct (touch_core_nil t1 (aft1 c) 4 7 (2 * Z.of_nat c - 14) (mE 1) _ beh (N - 6) (or_intror eq_refl) (down1 c Hc) ltac:(lia) (touch_dies c Y far beh N Hc ltac:(lia) W) X LX ltac:(lia) HE ltac:(lia) ltac:(lia))
    as (h & Z & k & c1 & A0 & A1 & A2 & A3 & A4 & A5 & R).
  exists h, Z, k, c1. repeat (split; [first [assumption|lia]|]). intros. apply progress_evstep, R.
Qed.
End Side1.
End lin3zg_touch.
