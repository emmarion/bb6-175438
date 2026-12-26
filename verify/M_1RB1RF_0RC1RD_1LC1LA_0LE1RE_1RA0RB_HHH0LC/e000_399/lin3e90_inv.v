From Coq Require Import Lia.
From L3 Require Import lin3e90_dig.
From Coq Require Import List Arith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition hf (d : nat) : Z := Z.of_nat (Nat.div2 d).
Lemma hf_spec d : (2 * hf d <= Z.of_nat d <= 2 * hf d + 1)%Z.
Proof. unfold hf. pose proof (Nat.div2_odd d) as H. destruct (Nat.odd d); cbn [Nat.b2n] in H; lia. Qed.
Definition step (x : Z * Z) (d : nat) : Z * Z := (Z.of_nat d + 2 * snd x, 1 - Z.of_nat d + 2 * fst x)%Z.
Fixpoint stD (x : Z * Z) (D : list nat) : Z * Z := match D with [] => x | d :: D' => stD (step x d) D' end.
Fixpoint st (K : list nat) : Z * Z := match K with [] => (0, 0)%Z | d :: K' => step (st K') d end.
Fixpoint AK (K : list nat) : Prop := match K with [] => True | d :: K' => (hf d <= fst (st K'))%Z /\ AK K' end.
Fixpoint AD (x : Z * Z) (D : list nat) : Prop := match D with [] => True | d :: D' => (hf d <= fst x)%Z /\ AD (step x d) D' end.
Definition J (K D : list nat) : Prop := AK K /\ AD (st K) D.
Definition Inv (D : list nat) : Prop := AD (0, 0)%Z D.
Definition fin (D : list nat) : Z * Z := stD (0, 0)%Z D.
Definition fs (D : list nat) : Z := fst (fin D).
Lemma J_unzip K : forall D, J K D -> Inv (rev K ++ D) /\ fin (rev K ++ D) = stD (st K) D.
Proof.
  induction K as [|d K IH]; intros D [HA HD]; [split; [exact HD|reflexivity]|].
  cbn [rev]. rewrite <- app_assoc. cbn [app]. cbn [AK] in HA. destruct HA as [H1 H2].
  apply IH. split; [exact H2|]. cbn [AD]. split; [exact H1|exact HD].
Qed.
Lemma stD_app x A : forall B, stD x (A ++ B) = stD (stD x A) B.
Proof. revert x. induction A as [|a A IH]; intros x B; [reflexivity|]. cbn [app stD]. apply IH. Qed.
Lemma AD_app A : forall x B, AD x (A ++ B) <-> AD x A /\ AD (stD x A) B.
Proof. induction A as [|a A IH]; intros x B; cbn [app AD stD]; [tauto|]. rewrite IH. tauto. Qed.
Lemma st_turn K' p d : 2 <= d -> 1 <= p -> st ((d - 2) :: (p - 1) :: K') = st (d :: p :: K').
Proof. intros. cbn [st]. unfold step. destruct (st K') as [s t]. cbn [fst snd]. f_equal; lia. Qed.
Lemma st_carry K'' pp d : 2 <= d -> st ((d - 2) :: 1 :: S pp :: K'') = st (d :: 0 :: pp :: K'').
Proof. intros. cbn [st]. unfold step. destruct (st K'') as [s t]. cbn [fst snd]. f_equal; lia. Qed.
Lemma st_ct K'' pp d : 4 <= d -> st ((d - 4) :: 0 :: S pp :: K'') = st (d :: 0 :: pp :: K'').
Proof. intros. cbn [st]. unfold step. destruct (st K'') as [s t]. cbn [fst snd]. f_equal; lia. Qed.
Lemma AK_turn K' p d : AK (p :: K') -> Z.le (hf d) (fst (st (p :: K'))) -> 2 <= d -> 1 <= p -> AK ((d - 2) :: (p - 1) :: K').
Proof.
  cbn [AK st]. unfold step. destruct (st K') as [s t]. cbn [fst snd]. intros [H1 H2] H3 H4 H5.
  pose proof (hf_spec d). pose proof (hf_spec (d - 2)). pose proof (hf_spec p). pose proof (hf_spec (p - 1)).
  split; [lia|]. split; [lia|exact H2].
Qed.
Lemma AK_carry K'' pp d : AK (0 :: pp :: K'') -> Z.le (hf d) (fst (st (0 :: pp :: K''))) -> 2 <= d -> AK ((d - 2) :: 1 :: S pp :: K'').
Proof.
  cbn [AK st]. unfold step. destruct (st K'') as [s t]. cbn [fst snd]. intros (H1 & H2 & H3) H4 H5.
  pose proof (hf_spec d). pose proof (hf_spec (d - 2)). pose proof (hf_spec pp). pose proof (hf_spec (S pp)).
  change (hf 0) with 0%Z in *. change (hf 1) with 0%Z.
  split; [lia|]. split; [lia|]. split; [lia|exact H3].
Qed.
Lemma AK_ct K'' pp d : AK (0 :: pp :: K'') -> Z.le (hf d) (fst (st (0 :: pp :: K''))) -> 4 <= d -> AK ((d - 4) :: 0 :: S pp :: K'').
Proof.
  cbn [AK st]. unfold step. destruct (st K'') as [s t]. cbn [fst snd]. intros (H1 & H2 & H3) H4 H5.
  pose proof (hf_spec d). pose proof (hf_spec (d - 4)). pose proof (hf_spec pp). pose proof (hf_spec (S pp)).
  change (hf 0) with 0%Z in *.
  split; [lia|]. split; [lia|]. split; [lia|exact H3].
Qed.
Lemma AK_end0 K2 b : AK (0 :: b :: K2) -> Z.le 2 (fst (st (0 :: b :: K2))) -> AK (0 :: S b :: K2).
Proof.
  cbn [AK st]. unfold step. destruct (st K2) as [s t]. cbn [fst snd]. intros (H1 & H2 & H3) H4.
  pose proof (hf_spec b). pose proof (hf_spec (S b)). change (hf 0) with 0%Z in *.
  split; [lia|]. split; [lia|exact H3].
Qed.
Lemma AK_end1 K1 f : AK (S f :: K1) -> AK (f :: K1).
Proof. cbn [AK]. intros [H1 H2]. pose proof (hf_spec f). pose proof (hf_spec (S f)). split; [lia|exact H2]. Qed.
Fixpoint potD (pos : nat) (D : list nat) : nat :=
  match D with
  | [] => 0
  | d :: D' => match D' with
               | [] => 2 * pos * d
               | _ => (if Nat.even (length D') then 2 * pos * (d - 1) else d - 1) + potD (S pos) D'
               end
  end.
Fixpoint potK (hi : bool) (K : list nat) : nat :=
  match K with [] => 0 | d :: K' => (if hi then 2 * length K * (d - 1) else d - 1) + potK (negb hi) K' end.
Lemma evS n : Nat.even (S n) = negb (Nat.even n).
Proof. rewrite Nat.even_succ, <- Nat.negb_even. reflexivity. Qed.
Lemma potD_cons pos d D' : D' <> [] ->
  potD pos (d :: D') = (if Nat.even (length D') then 2 * pos * (d - 1) else d - 1) + potD (S pos) D'.
Proof. destruct D'; [congruence|reflexivity]. Qed.
Lemma pot_zip K : forall D, D <> [] -> potD 1 (rev K ++ D) = potK (Nat.even (length D)) K + potD (S (length K)) D.
Proof.
  induction K as [|d K IH]; intros D HD; [reflexivity|].
  cbn [rev]. rewrite <- app_assoc. cbn [app]. rewrite IH by discriminate. rewrite (potD_cons _ d D HD).
  cbn [length potK]. rewrite evS. destruct (Nat.even (length D)); cbn [negb]; lia.
Qed.
Lemma pot_zip1 K f : potD 1 (rev (f :: K)) = potK false K + 2 * S (length K) * f.
Proof. cbn [rev]. rewrite pot_zip by discriminate. reflexivity. Qed.
Lemma pot_turn K' p d D' : 2 <= d -> 1 <= p ->
  potD 1 (rev ((d - 2) :: (p - 1) :: K') ++ D') + 1 <= potD 1 (rev (p :: K') ++ d :: D').
Proof.
  intros Hd Hp. destruct D' as [|d2 D2].
  - rewrite app_nil_r, pot_zip1, (pot_zip (p :: K') [d]) by discriminate. cbn [potK potD length Nat.even negb]. nia.
  - rewrite !pot_zip by discriminate. rewrite (potD_cons _ d (d2 :: D2)) by discriminate.
    cbn [length]. rewrite !evS. cbn [potK length]. destruct (Nat.even (length D2)); cbn [negb]; nia.
Qed.
Lemma pot_carry K'' pp d D' : 2 <= d ->
  potD 1 (rev ((d - 2) :: 1 :: S pp :: K'') ++ D') + (if Nat.even (length D') then 2 else 0) <= potD 1 (rev (0 :: pp :: K'') ++ d :: D').
Proof.
  intros Hd. destruct D' as [|d2 D2].
  - rewrite app_nil_r, pot_zip1, (pot_zip (0 :: pp :: K'') [d]) by discriminate. cbn [potK potD length Nat.even negb]. nia.
  - rewrite !pot_zip by discriminate. rewrite (potD_cons _ d (d2 :: D2)) by discriminate.
    cbn [length]. rewrite !evS. cbn [potK length]. destruct (Nat.even (length D2)); cbn [negb]; nia.
Qed.
Lemma pot_ct K'' pp d D' : 4 <= d ->
  potD 1 (rev ((d - 4) :: 0 :: S pp :: K'') ++ D') + 1 <= potD 1 (rev (0 :: pp :: K'') ++ d :: D').
Proof.
  intros Hd. destruct D' as [|d2 D2].
  - rewrite app_nil_r, pot_zip1, (pot_zip (0 :: pp :: K'') [d]) by discriminate. cbn [potK potD length Nat.even negb]. nia.
  - rewrite !pot_zip by discriminate. rewrite (potD_cons _ d (d2 :: D2)) by discriminate.
    cbn [length]. rewrite !evS. cbn [potK length]. destruct (Nat.even (length D2)); cbn [negb]; nia.
Qed.
Lemma pot_end1 K1 f : potD 1 (rev (f :: K1)) + 1 <= potD 1 (rev (S f :: K1)).
Proof. rewrite !pot_zip1. nia. Qed.
Lemma pot_end0 K2 b : potD 1 (rev (0 :: S b :: K2)) <= potD 1 (rev (0 :: b :: K2)) + 1.
Proof. rewrite !pot_zip1. cbn [potK length]. lia. Qed.
Fixpoint alt (lo : bool) (K : list nat) : Prop :=
  match K with [] => True | d :: K1 => d <= (if lo then 2 else 1) /\ alt (negb lo) K1 end.
Definition good (hi : bool) (K : list nat) : Prop :=
  match K with
  | [] => True
  | d :: K1 => d <= 1 /\ (if hi then match K1 with [] => True | b :: K2 => b <= 1 /\ alt false K2 end else alt false K1)
  end.
Definition PF (D : list nat) : Prop := exists K1, rev D = 0 :: K1 /\ alt true K1.
Lemma good_push e K d : good (negb e) K -> d <= 1 -> good e (d :: K).
Proof.
  destruct e; cbn [negb good]; intros G Hd; (split; [exact Hd|]).
  - destruct K as [|b K2]; [exact I|]. exact G.
  - destruct K as [|p K1]; [exact I|]. cbn [alt negb]. destruct G as [G1 G2]. split; [exact G1|].
    destruct K1 as [|b K2]; [exact I|]. cbn [alt negb]. destruct G2. split; [lia|assumption].
Qed.
Lemma scan K0 : forall D K, D <> [] -> J K D ->
  match dsc (K ++ K0) D with
  | DTurn D' => exists D1, D' = rev K0 ++ D1 /\ Inv D1 /\ fin D1 = stD (st K) D /\ length D1 = length K + length D /\
                 potD 1 D1 + 1 <= potD 1 (rev K ++ D)
  | DEnd K' => exists K1, K' = K1 ++ K0 /\ AK K1 /\ st K1 = stD (st K) D /\ length K1 = length K + length D /\
                 potD 1 (rev K1) <= potD 1 (rev K ++ D) /\
                 (potD 1 (rev K1) + 2 <= potD 1 (rev K ++ D) \/ (good (Nat.even (length D)) K -> good true K1))
  | DFail => False
  end.
Proof.
  induction D as [|d D' IH]; intros K Hne [HA HD]; [congruence|]. clear Hne.
  cbn [AD] in HD. destruct HD as [Hd HD']. pose proof (hf_spec d) as Hhf.
  cbn [dsc]. destruct (Nat.leb_spec d 1) as [Hd1|Hd2].
  -
    assert (HJ : J (d :: K) D') by (split; [cbn [AK]; split; assumption|exact HD']).
    destruct D' as [|d2 D2].
    + cbn [dsc]. exists (d :: K). split; [reflexivity|]. split; [exact (proj1 HJ)|]. split; [reflexivity|].
      split; [cbn [length]; lia|]. split; [cbn [rev]; lia|]. right. intro G. apply (good_push true K d G Hd1).
    + specialize (IH (d :: K) ltac:(discriminate) HJ). change ((d :: K) ++ K0) with (d :: K ++ K0) in IH.
      replace (rev (d :: K) ++ d2 :: D2) with (rev K ++ d :: d2 :: D2) in IH by (cbn [rev]; rewrite <- app_assoc; reflexivity).
      destruct (dsc (d :: K ++ K0) (d2 :: D2)) as [Dt|Ke|]; [| |exact IH].
      * destruct IH as (D1 & E1 & E2 & E3 & E4 & E5). exists D1. split; [exact E1|]. split; [exact E2|].
        split; [exact E3|]. split; [cbn [length] in *; lia|exact E5].
      * destruct IH as (K1 & E1 & E2 & E3 & E4 & E5 & E6). exists K1. split; [exact E1|]. split; [exact E2|].
        split; [exact E3|]. split; [cbn [length] in *; lia|]. split; [exact E5|].
        destruct E6 as [E6|E6]; [left; exact E6|right]. intro G. apply E6. apply good_push; [|exact Hd1].
        rewrite <- evS. exact G.
  - destruct K as [|p K'].
    + exfalso. cbn [st fst] in Hd. lia.
    + cbn [app]. destruct (Nat.leb_spec 1 p) as [Hp|Hp].
      *
        exists (rev ((d - 2) :: (p - 1) :: K') ++ D').
        split; [cbn [rev]; rewrite rev_app_distr, <- !app_assoc; reflexivity|].
        assert (HJ : J ((d - 2) :: (p - 1) :: K') D').
        { split; [apply AK_turn; assumption|]. rewrite st_turn by assumption. exact HD'. }
        destruct (J_unzip _ _ HJ) as [I1 I2]. split; [exact I1|]. split; [rewrite I2, st_turn by assumption; reflexivity|].
        split; [rewrite length_app; cbn [rev length]; rewrite !length_app, length_rev; cbn [length]; lia|].
        apply pot_turn; assumption.
      * assert (p = 0) by lia. subst p. destruct K' as [|pp K''].
        { exfalso. cbn [st step fst snd] in Hd. lia. }
        cbn [app].
        destruct (Nat.leb_spec d 3) as [Hd3|Hd4].
        --
           assert (HJ : J ((d - 2) :: 1 :: S pp :: K'') D').
           { split; [apply AK_carry; assumption|]. rewrite st_carry by assumption. exact HD'. }
           pose proof (pot_carry K'' pp d D' Hd2) as HP.
           destruct D' as [|d2 D2].
           ++ cbn [dsc]. exists ((d - 2) :: 1 :: S pp :: K''). split; [reflexivity|]. split; [exact (proj1 HJ)|].
              split; [rewrite st_carry by assumption; reflexivity|]. split; [cbn [length]; lia|].
              rewrite app_nil_r in HP. cbn [length Nat.even] in HP. split; [lia|left; lia].
           ++ specialize (IH ((d - 2) :: 1 :: S pp :: K'') ltac:(discriminate) HJ).
              change (((d - 2) :: 1 :: S pp :: K'') ++ K0) with ((d - 2) :: 1 :: S pp :: K'' ++ K0) in IH.
              destruct (dsc ((d - 2) :: 1 :: S pp :: K'' ++ K0) (d2 :: D2)) as [Dt|Ke|]; [| |exact IH].
              ** destruct IH as (D1 & E1 & E2 & E3 & E4 & E5). exists D1. split; [exact E1|]. split; [exact E2|].
                 split; [rewrite E3, st_carry by assumption; reflexivity|]. split; [cbn [length] in *; lia|lia].
              ** destruct IH as (K1 & E1 & E2 & E3 & E4 & E5 & E6). exists K1. split; [exact E1|]. split; [exact E2|].
                 split; [rewrite E3, st_carry by assumption; reflexivity|]. split; [cbn [length] in *; lia|]. split; [lia|].
                 destruct E6 as [E6|E6]; [left; lia|].
                 destruct (Nat.even (length (d2 :: D2))) eqn:EV; [left; lia|right].
                 intro G. apply E6. change (length (d :: d2 :: D2)) with (S (length (d2 :: D2))) in G. rewrite evS, EV in G. cbn [negb good] in G. destruct G as (_ & G1 & G2).
                 cbn [good alt negb]. repeat split; try lia. exact G2.
        --
           exists (rev ((d - 4) :: 0 :: S pp :: K'') ++ D').
           split; [cbn [rev]; rewrite rev_app_distr, <- !app_assoc; reflexivity|].
           assert (HJ : J ((d - 4) :: 0 :: S pp :: K'') D').
           { split; [apply AK_ct; assumption|]. rewrite st_ct by assumption. exact HD'. }
           destruct (J_unzip _ _ HJ) as [I1 I2]. split; [exact I1|]. split; [rewrite I2, st_ct by assumption; reflexivity|].
           split; [rewrite length_app; cbn [rev length]; rewrite !length_app, length_rev; cbn [length]; lia|].
           apply pot_ct; assumption.
Qed.
