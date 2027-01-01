(* Close behind a V register a frozen word is simply the rest of its own digits. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require raw_register.
From L3 Require word_cell_count. From L3 Require Import digit_repair frozen_word.
Import ListNotations.
Import sweep_tape sweep_round register_round register_jump word_value frozen_word digit_sum digit_repair register_state raw_register.
Local Open Scope nat_scope.
Lemma fzr_dg p : fzr p = T0 :: enc (dg (blk p (Lp p - 2)) ++ [0]).
Proof. exact (f_equal (fun l => tl (tl l)) (fzr_eq p)). Qed.
Theorem joins p n x : Raw KV (S n) x -> let T := pC :: pA :: blk p (Lp p - 2) in (0 <= p4 (S (S p)) * val KV x + Ew T)%Z -> exists y,
  Raw K1 (S n + 2 * S (S p)) y /\ (val K1 y = p4 (S (S p)) * val KV x + Ew T)%Z /\ forall l m r, cfgD KV x l m (fzB p ([S1] *> r)) = cfgD K1 y l m r.
Proof.
  intros (Hlo & L & I) T V. destruct x as [B lo]. unfold val, dig, cfgD in *. cbn [isV bodyD tipD fst snd kT] in *.
  replace (B ++ [lo; 0]) with ((B ++ [lo]) ++ [0]) in * by (rewrite <- app_assoc; reflexivity). unfold Inv in I. apply AD_app in I. destruct I as (I & _).
  destruct (sums _ I) as (Sa & Sb & _). unfold fs, fin in *. rewrite (stD_app _ (B ++ [lo])) in V |- *.
  destruct (stD (0, 0)%Z (B ++ [lo])) as [s t] eqn:E. cbn [fst snd stD] in *. unfold digit_sum.step in *. cbn [fst snd] in *.
  assert (LT : length T = S (S p)) by (unfold T; cbn [length]; rewrite blk_len; reflexivity).
  destruct (word_sums T s t) as (F & _). rewrite LT in F. exists (B ++ [lo] ++ dg T ++ [0], 0). unfold Raw, dig.
  cbn [isV bodyD fst snd]. rewrite (app_assoc B [lo]).
  split; [split; [lia|split]|split].
  - rewrite !length_app, word_cell_count.dg_len', LT in *. cbn [length] in *. lia.
  - unfold Inv. apply AD_app. split; [exact I|]. rewrite E. apply word_AD; [assumption|assumption|]. rewrite LT. lia.
  - rewrite stD_app, E, F. lia.
  - intros l m r. unfold cfgR, CHr. do 2 f_equal. unfold fzB. rewrite (fzr_dg p). unfold T.
    assert (C : tc (tailOf lo) *> [S1]^^7 *> rs (T1 :: T0 :: enc (dg (blk p (Lp p - 2)) ++ [0])) ([S1] *> r) = rs (enc [lo; 0; 0])
      (rs (T1 :: T0 :: enc (dg (blk p (Lp p - 2)) ++ [0])) ([S1] *> r))) by (destruct lo as [|[|[|lo]]]; [reflexivity|reflexivity|reflexivity|lia]).
    rewrite C.
    change (rs (T1 :: T0 :: enc (dg (blk p (Lp p - 2)) ++ [0])) ([S1] *> r)) with (rs (enc [1; 0]) (rs (enc (dg (blk p (Lp p - 2)) ++ [0])) ([S1] *> r))).
    cbn [dg pdig]. rewrite <- !app_assoc. cbn [app].
    change (2 :: B ++ lo :: 0 :: 0 :: 1 :: 0 :: dg (blk p (Lp p - 2)) ++ [0]) with ((2 :: B) ++ [lo; 0; 0] ++ [1; 0] ++ dg (blk p (Lp p - 2)) ++ [0]).
    rewrite !enc_app, !rs_app. reflexivity.
Qed.
