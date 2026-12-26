(* lin3xi3_desc: THE COLLISION OF LEVEL 209, tape part (p a variable).  A register KE at residue 0 meets the short frozen word fzB p; the gap g1 behind it is too short:
   the small register that wakes up (state phi_O(p, 2L-2)) meets the older word fzB P1, dies on it and REFREEZES as fzB p (lin3w58_desc.small_life, which proves this for any word size).
   The big register finds 0^(3e+20) fzB p 0^Y and the train of the older word. *)
From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3d26_debris lin3c2_coll lin3d25_train lin3e50_btrain lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec lin3e51_blife lin3e51_wake lin3e51_wakef lin3e54_wake0 lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_v1 lin3e90_endd.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e93_frz lin3e98_frz0 lin3w58_life lin3w58_desc.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition cbeh (p P1 e g : nat) (r : side) : side := fzB p ([S0]^^(Z.to_nat (gapYn p P1 e)) *> fbehind P1 g r).
Section Coll.
Variables (p P1 : nat) (Y : list rt).
Hypothesis Hp : 2 <= p.
Hypothesis HP : p + 1 <= P1.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO p (2 * Lp p - 1)).
Variables e g1 g : nat.
Hypothesis HE : bandE p e.
Hypothesis Hg1 : g1 + rl (Tp :: T1 :: Y) = e + 4 * p + 12.
Lemma life_walkE D l m r : D <> [] ->
  CBr (base l m) (stk D) [] ([S1]^^7 *> rs (T1 :: Y) ([S0]^^g1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r))) -[tm]->*
  cfgR l m (enc (inc_head (D ++ [0]))) ([S0]^^(3 * e + 20) *> cbeh p P1 e g r).
Proof.
  intro HD. pose proof (Lp_ge5 p ltac:(lia)) as HL.
  destruct (conjO p (2 * Lp p - 1) tE (or_introl eq_refl) ltac:(lia)) as [c Hc].
  replace (2 * Lp p - 1 - 1) with (2 * Lp p - 2) in Hc by lia.
  pose proof (roundT_cells _ _ _ _ _ Hc) as C1. cbn [tlen tc length] in C1. rewrite <- EY in C1, Hc.
  pose proof (clO_le p (2 * Lp p - 2)) as BD. unfold clO in BD.
  assert (PB : 9 * p + 13 <= e).
  { destruct HE as (B1 & _). unfold polyL in B1. assert (5 * p + 8 <= lin3e93_frz.mf p) by (unfold lin3e93_frz.mf; nia). lia. }
  set (r1 := g1 - c). assert (EN : g1 = c + r1) by (unfold r1; lia).
  eapply evstep_trans; [apply contact7z|].
  rewrite EN, zeros_add.
  eapply evstep_trans; [exact (after_gadget (base (ls (base l m) (2 :: stk D)) 2) Y tE _ tE c _ Hc)|].
  eapply evstep_trans; [exact (small_life p P1 e r1 g Hp HP HE ltac:(unfold clO, r1; lia) (base l m) (2 :: stk D) r)|].
  replace (3 * e + 21) with (S (3 * e + 20)) by lia.
  assert (HW : walk (2 :: stk D) (repeat Tp (S (3 * e + 20))) = Some (enc (inc_head (D ++ [0])) ++ repeat Tp (3 * e + 20))).
  { change (2 :: stk D) with ((0 + 2) :: stk D). rewrite <- stk_snoc. cbn [repeat].
    rewrite walk_stk by (try reflexivity; intro Hn; apply app_eq_nil in Hn; destruct Hn; discriminate). reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ HW (ex_intro _ _ (or_intror eq_refl)))|].
  unfold cfgR, CHr. rewrite rs_app. rewrite <- (app_nil_r (repeat Tp (3 * e + 20))), rs_repP. cbn [rs].
  apply evstep_refl.
Qed.
Lemma touchE D K l n r : sweepE [3] (enc D) = End (stkL K) ->
  cfgR l n (enc (2 :: D)) (tc tE *> [S1]^^7 *> rs (T1 :: Y) ([S0]^^g1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r))) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K ++ [0])) ([S0]^^(3 * e + 20) *> cbeh p P1 e g r).
Proof.
  intro HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|]. rewrite stkL_stk.
  eapply evstep_trans; [apply (life_walkE (1 :: rev K) l (3 + n) r); discriminate|].
  apply evstep_refl.
Qed.
Theorem coll_law h X : h <= 1 -> (0 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf0 (length X)) + 1) + 12 * Z.of_nat (length X) + 16 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf0 (length X) + 1) + 12 * length X + 12 <= 3 * e + 20 ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * Eh [h] X - 4 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf0 (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> [S1]^^7 *> rs (T1 :: Y) ([S0]^^g1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r))) -[tm]->+
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(3 * e + 20 - c) *> cbeh p P1 e g r).
Proof.
  intros Hh HX HS HR. destruct (hd1_string h X Hh HX) as (S1 & S2 & S3 & S4). pose proof (p4pos (length X)) as HP4.
  rewrite app_assoc in S1, S2, S3, S4.
  destruct (preP_core ([h] ++ dg X) (length X) tE S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X + 1) by (rewrite B3, length_app, dg_len; cbn [length]; lia).
  assert (F1 : (0 <= fst (st (0%nat :: K2)))%Z) by (h01 h; lia).
  destruct (dn_f0 p ltac:(lia) (Nfz p) (frz_room0 p) K2 (length X) B1 F1 B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev (0 :: K2) ++ [0]) <= mf0 (length X)) by (unfold mf0; rewrite LK in I3; nia).
  destruct (finish tE [] (rev (0 :: K2) ++ [0]) (mf0 (length X)) (1 + length X) (or_introl eq_refl) eq_refl I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(h01 h; lia)) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), cf. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; lia|]. split; [lia|].
  intros l n r. change (regP [h] X) with (enc (2 :: ([h] ++ dg X) ++ [0])). eapply evstep_progress_trans; [apply R1|].
  eapply progress_evstep_trans; [exact (touchE D' (0 :: K2) l (3 * j + n) r B6)|].
  replace (3 * e + 20) with (cf + (3 * e + 20 - cf)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) _).
Qed.
End Coll.
