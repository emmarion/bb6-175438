From Coq Require Import Lia. Unset Lia Cache. Unset Nia Cache.
(* lin3z09: text and proofs of lin3z04_iter.v over the word map lin3z09_blk.blkY (constant work per letter); same theorems.
   For L3 = 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s4_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s14_rsim lin3s19_end lin3s20_front lin3s20_junc lin3s21_fold.
From L3 Require Import lin3e0_sim7 lin3s10_lm lin3s14_rmac1 lin3s14_rmac2 lin3s14_rsweep lin3s14_rfdesc lin3s14_chain lin3s14_fb lin3s14_sim lin3s16_sim lin3s17_sim lin3s18_vdesc lin3s15_sim.
From L3 Require Import lin3r_rules lin3b2_walk lin3b2_shift lin3s11_sim lin3s11_chain lin3s13_ms48 lin3r_round lin3t_round lin3k_phi lin3b2_fast.
From L3 Require lin3s4_ident lin3s4_iter lin3s10_core lin3s10_phi lin3e4_loc lin3e4_memo scout1_wlift lin3m3_chain lin3r17_abs lin3s16_abs lin3s16_ctrain lin3e11_left lin3s15_lift lin3s11_abs lin3s5_absorb lin3r4_loc lin3s12_sim lin3s12_sweep lin3s4_sweep3 lin3s6_guard lin3r4_win lin3r3_macro lin3s3_vdesc lin3s3_ret lin3e0_sim lin3e1b_sim8 lin3e1b_sim9 lin3e1b_fastphi2 lin3s5_vdesc lin3s8_chain lin3s9_chain lin3s9_fresh lin3s9_flev lin3s9_tok lin3s14_ffast lin3s14_fdesc lin3s2_train lin3s9_uo lin3s5_chain.
From L3 Require Import lin3s17_cross lin3t_rules lin3e12_ret lin3e17_ret lin3e9_unit lin3e9_inv lin3e9_ret lin3e12_place lin3e20_zone lin3e20_asc lin3e11_left.
From L3 Require Import lin3s22_ident lin3s13_fdacc lin3s22_once lin3e44_reach lin3e46_kern lin3e46_reach lin3e47_chain lin3e47_frame.
From L3 Require Import lin3s14_ffast lin3s14_fdesc lin3s11_train.
From L3 Require lin3c4_cdiv.
From L3 Require Import lin3r13_tlaw lin3r13_train lin3r14_win lin3r14_train lin3r14_mf lin3s7_blk lin3s7_cells lin3s7_child lin3s8_bor lin3s8_chain lin3s8_absorb.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3z09_reg.
Set Warnings "-abstract-large-number".
From L3 Require Import lin3e47_fast lin3c6_fast lin3c6_eng lin3z09_blk.
From L3 Require Import lin3z09_h2.


Definition canonFH (X : list lin3r_round.rt) (T : tailT) : option (fam * N) :=
  match lin3m3_child.rt2dg X 0 with
  | Some Dl =>
    match decodeY Dl T with
    | Some (Fm, sm) =>
      let PS := phiFNH2 Fm sm in
      if (famOKb Fm && (sm <=? lin3e0_fastphi.maxSNW Fm)%N && rts_eqb X (enc (fst PS)) && tail_eqb T (snd PS))%bool
      then Some (Fm, sm) else None
    | None => None
    end
  | None => None
  end.
Lemma canonFH_eq X T : canonFH X T = lin3m3_chain.canonF X T.
Proof.
  unfold canonFH, lin3m3_chain.canonF. destruct (lin3m3_child.rt2dg X 0); [|reflexivity].
  rewrite ?decodeY_eq. destruct (lin3e0_sim7.decodeW _ T) as [[Fm sm]|]; [|reflexivity]. cbv zeta. rewrite phiFNH2_eq. reflexivity.
Qed.
Fixpoint itlH (fuel : nat) (X : list lin3r_round.rt) (T : tailT) (G : N) (k u : nat) {struct fuel}
  : list lin3r_round.rt * tailT * nat * nat :=
  match fuel with
  | O => (X, T, k, u)
  | S f =>
    match roundT X T with
    | Some (Y, T', c) =>
      if (N.of_nat (u + c) <=? G)%N then
        match (if ((k <? 4) || (k mod 32 =? 0))%bool then canonFH Y T' else None) with
        | Some _ => (Y, T', S k, u + c)
        | None => itlH f Y T' G (S k) (u + c)
        end
      else (X, T, k, u)
    | None => (X, T, k, u)
    end
  end.
Lemma itlH_eq fuel : forall X T G k u, itlH fuel X T G k u = lin3s4_iter.itl fuel X T G k u.
Proof.
  induction fuel as [|f IH]; intros X T G k u; [reflexivity|]. cbn [itlH lin3s4_iter.itl].
  destruct (roundT X T) as [[[Y T'] c]|]; [|reflexivity].
  destruct (N.of_nat (u + c) <=? G)%N; [|reflexivity].
  destruct ((k <? 4) || (k mod 32 =? 0))%bool; [rewrite canonFH_eq|];
    [destruct (lin3m3_chain.canonF Y T'); [reflexivity|apply IH]|apply IH].
Qed.
Definition try_iterH (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vR v with
  | (S0, G) :: Rt =>
    match itlH lin3s4_iter.maxIter (vX v) (vT v) G 0 0 with
    | (Z, T', k, u) =>
      if Nat.leb 2 k then
        Some (lm_out (vL0 v) (vn v + 3 * N.of_nat k) Z T' (pushn S0 (G - N.of_nat u) Rt), N.of_nat k)
      else None
    end
  | _ => None
  end.
Definition try_iterVH (v : lmv) (c : rcfg) : option (rcfg * N) := if wordShort_v v then try_iterH v c else None.
Lemma try_iterVH_eq v c : try_iterVH v c = try_iterVW v c.
Proof.
  unfold try_iterVH, try_iterVW, try_iterH, try_iterW. destruct (wordShort_v v); [|reflexivity].
  destruct (vR v) as [|[[] G] Rt]; [reflexivity| |reflexivity]. rewrite itlH_eq. reflexivity.
Qed.
Definition e418H : lsmac := fo (liftLRW2 try_iterVH iterG).
Lemma e418H_eq x : e418H x = ent 64 418 x.
Proof.
  change (ent 64 418 x) with (fo iterT x). unfold e418H. apply fo_ext. unfold iterT. apply liftLRW2_eq.
  intros v c. rewrite try_iterVH_eq. apply try_iterVW_eq.
Qed.
Lemma e418H_sound : LSound e418H.
Proof. intros x y k H. rewrite e418H_eq in H. exact (proj1 (ent_FM 64 418) _ _ _ H). Qed.

(* ---------- a counted runner: two macros, then a script of the scripted engine ---------- *)
