From BusyCoq Require BB62.
From L3 Require lin3e0_fastphi lin3m3_chain lin3m3_child lin3s4_iter.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s11_frame lin3s14_lmove lin3e0_sim7 lin3s10_lm lin3r_round lin3t_round lin3k_phi lin3s22_once lin3e47_frame.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e47_fast lin3z04_h2.
Definition canonFH (X : list lin3r_round.rt) (T : tailT) : option (fam * N) :=
  match lin3m3_child.rt2dg X 0 with
  | Some Dl =>
    match lin3e0_sim7.decodeW Dl T with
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
  destruct (lin3e0_sim7.decodeW _ T) as [[Fm sm]|]; [|reflexivity]. cbv zeta. rewrite phiFNH2_eq. reflexivity.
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
