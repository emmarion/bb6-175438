(* One pass: a pass that turns lowers the digit sum by three, a pass that reads puts two more digits in place. Neither changes the value but by what it reads. *)
From Coq Require Import Lia.
From L3 Require register_jump word_cell_count.
From L3 Require Import digit_pass.
Import register_jump.
From Coq Require Import List Arith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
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
Lemma AK_turn K' p d : AK (p :: K') -> Z.le (hf d) (fst (st (p :: K'))) -> 2 <= d -> AK ((d - 2) :: (p - 1) :: K').
Proof.
  cbn [AK st]. unfold step. destruct (st K') as [s t]. cbn [fst snd]. intros [H1 H2] H3 H4.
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
(* The two sums of a digit string: together they are fixed by the length alone. *)
Lemma sums_from D : forall s t, (0 <= s)%Z -> (0 <= t)%Z -> AD (s, t) D ->
  (0 <= fst (stD (s, t) D) /\ 0 <= snd (stD (s, t) D) /\ fst (stD (s, t) D) + snd (stD (s, t) D) + 1 = 2 ^ Z.of_nat (length D) * (s + t + 1))%Z.
Proof.
  induction D as [|d D IH]; intros s t S T A; [cbn [stD length fst snd]; rewrite Z.pow_0_r; lia|]. destruct A as [H A].
  cbn [fst] in H. pose proof (hf_spec d). cbn [stD length]. unfold step in *. cbn [fst snd] in *.
  destruct (IH (Z.of_nat d + 2 * t)%Z (1 - Z.of_nat d + 2 * s)%Z ltac:(lia) ltac:(lia) A) as (B1 & B2 & B3).
  repeat split; [exact B1|exact B2|]. rewrite B3, Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.
Lemma sums D : Inv D -> (0 <= fst (fin D) /\ 0 <= snd (fin D) /\ fst (fin D) + snd (fin D) + 1 = 2 ^ Z.of_nat (length D))%Z.
Proof. intro H. destruct (sums_from D 0 0 (Z.le_refl 0) (Z.le_refl 0) H) as (A & B & C). fold (fin D) in A, B, C. lia. Qed.
(* dsum : the digit sum; a pass that turns takes 3 off it.
   tame k D : the digits at an even distance below k from the right end are at most 1.  No pass spoils this,
   and a pass that reads carries it from k to k + 2: a carry leaves a 2 two places to the left of a digit which was too large.
   settled k r K : the same for the stack K with r digits to the right of it; there all digits are at most 2. *)
Lemma dsum_rev K : dsum (rev K) = dsum K.
Proof. induction K as [|a K IH]; [reflexivity|]. cbn [rev dsum]. rewrite word_cell_count.dsum_app, IH. cbn [dsum]. lia. Qed.
Fixpoint tame (k : nat) (D : list nat) : Prop :=
  match D with [] => True | d :: D' => (Nat.even (length D') = true -> length D' < k -> d <= 1) /\ tame k D' end.
Fixpoint settled (k r : nat) (K : list nat) : Prop :=
  match K with [] => True | d :: K' => d <= 2 /\ (Nat.even r = true -> r < k -> d <= 1) /\ settled k (S r) K' end.
Definition bits (K : list nat) : Prop := match K with [] => True | a :: K' => a <= 1 /\ match K' with [] => True | b :: _ => b <= 1 end end.
Lemma tame0 D : tame 0 D.
Proof. induction D as [|d D IH]; [exact I|]. split; [lia|exact IH]. Qed.
Lemma settled_tame k K : forall D j, j <= k -> settled k (length D) K -> tame j D -> tame j (rev K ++ D).
Proof.
  induction K as [|d K IH]; intros D j L S T; [exact T|]. destruct S as (_ & S1 & S2).
  cbn [rev]. rewrite <- app_assoc. apply (IH (d :: D)); [exact L|exact S2|]. split; [intros; apply S1; lia || assumption|exact T].
Qed.
Fixpoint alt (lo : bool) (K : list nat) : Prop :=
  match K with [] => True | d :: K1 => d <= (if lo then 2 else 1) /\ alt (negb lo) K1 end.
Definition PF (D : list nat) : Prop := exists K1, rev D = 0 :: K1 /\ alt true K1.
Lemma evS n : Nat.even (S n) = negb (Nat.even n).
Proof. rewrite Nat.even_succ, <- Nat.negb_even. reflexivity. Qed.
Lemma settled_alt k K : forall r, r + length K <= k -> settled k r K -> alt (negb (Nat.even r)) K.
Proof.
  induction K as [|d K IH]; intros r L S; [exact I|]. destruct S as (S1 & S2 & S3). cbn [length] in L. split.
  - destruct (Nat.even r); [apply S2; [reflexivity|lia]|exact S1].
  - rewrite <- evS. apply IH; [lia|exact S3].
Qed.
Lemma settled_end k K : settled k 0 (0 :: K) -> tame k (rev (0 :: K)) /\ (length (0 :: K) <= k -> PF (rev (0 :: K))).
Proof.
  intro S. split.
  - rewrite <- (app_nil_r (rev (0 :: K))). exact (settled_tame k (0 :: K) [] k (le_n k) S I).
  - intro L. exists K. rewrite rev_involutive. split; [reflexivity|]. exact (settled_alt k K 1 L (proj2 (proj2 S))).
Qed.
(* One pass, from the stack K. *)
Lemma scan : forall D K, J K D ->
  match dsc K D with
  | DTurn D1 => Inv D1 /\ fin D1 = stD (st K) D /\ length D1 = length K + length D /\ dsum D1 + 3 = dsum K + dsum D /\
                 forall k, tame k D -> bits K -> settled (k + 2) (length D) K -> tame k D1
  | DEnd K1 => AK K1 /\ st K1 = stD (st K) D /\ length K1 = length K + length D /\ dsum K1 = dsum K + dsum D /\
                 forall k, tame k D -> bits K -> settled (k + 2) (length D) K -> bits K1 /\ settled (k + 2) 0 K1
  | DFail => False
  end.
Proof.
  induction D as [|d D' IH]; intros K [HA HD].
  { cbn [dsc length dsum stD]. repeat (split; [first [reflexivity|assumption|lia]|]). auto. }
  cbn [AD] in HD. destruct HD as [Hd HD']. cbn [dsc].
  (* the rest of the pass goes on with the stack K2 *)
  assert (GO : forall K2, AK K2 -> st K2 = st (d :: K) -> length K2 = S (length K) -> dsum K2 = dsum K + d ->
    (forall k, tame k (d :: D') -> bits K -> settled (k + 2) (S (length D')) K -> bits K2 /\ settled (k + 2) (length D') K2) ->
    match dsc K2 D' with
    | DTurn D1 => Inv D1 /\ fin D1 = stD (st K) (d :: D') /\ length D1 = length K + length (d :: D') /\
                     dsum D1 + 3 = dsum K + dsum (d :: D') /\
                     forall k, tame k (d :: D') -> bits K -> settled (k + 2) (length (d :: D')) K -> tame k D1
    | DEnd K1 => AK K1 /\ st K1 = stD (st K) (d :: D') /\ length K1 = length K + length (d :: D') /\
                     dsum K1 = dsum K + dsum (d :: D') /\
                     forall k, tame k (d :: D') -> bits K -> settled (k + 2) (length (d :: D')) K -> bits K1 /\ settled (k + 2) 0 K1
    | DFail => False
    end).
  { intros K2 A S L U W. assert (HJ : J K2 D') by (split; [exact A|rewrite S; exact HD']).
    specialize (IH K2 HJ). rewrite S, L, U in IH. cbn [length dsum].
    destruct (dsc K2 D') as [Dt|Ke|]; [| |exact IH]; destruct IH as (E2 & E3 & E4 & E5 & E6);
      (split; [exact E2|]); (split; [exact E3|]); (split; [lia|]); (split; [lia|]);
      intros k T1 T2 T3; destruct (W k T1 T2 T3); apply E6; first [exact (proj2 T1)|assumption]. }
  (* the pass turns: the stack K3 stays, the digits F come back *)
  assert (TURN : forall K3 F, J (rev F ++ K3) D' -> st (rev F ++ K3) = st (d :: K) -> length F + length K3 = S (length K) -> dsum F + dsum K3 + 3 = dsum K + d ->
    (forall k, tame k (d :: D') -> bits K -> settled (k + 2) (S (length D')) K -> tame k (F ++ D') /\ settled (k + 2) (length (F ++ D')) K3) ->
    let D1 := rev K3 ++ F ++ D' in Inv D1 /\ fin D1 = stD (st K) (d :: D') /\ length D1 = length K + length (d :: D') /\
      dsum D1 + 3 = dsum K + dsum (d :: D') /\
      forall k, tame k (d :: D') -> bits K -> settled (k + 2) (length (d :: D')) K -> tame k D1).
  { intros K3 F HJ S L U W. cbv zeta. destruct (J_unzip _ _ HJ) as [I1 I2].
    rewrite rev_app_distr, rev_involutive, <- app_assoc in I1, I2.
    split; [exact I1|]. split; [rewrite I2, S; reflexivity|].
    split; [rewrite !length_app, length_rev; cbn [length]; lia|]. split; [rewrite !word_cell_count.dsum_app, dsum_rev; cbn [dsum]; lia|].
    intros k T1 T2 T3. destruct (W k T1 T2 T3) as [W1 W2]. apply (settled_tame (k + 2)); [lia|exact W2|exact W1]. }
  destruct (Nat.leb_spec d 1) as [Hd1|Hd2].
  - apply (GO (d :: K)); [split; assumption|reflexivity|reflexivity|cbn [dsum]; lia|].
    intros k [T1 _] B S. split; [split; [exact Hd1|destruct K; [exact I|exact (proj1 B)]]|]. repeat split; [lia|lia|exact S].
  - pose proof (hf_spec d) as Hhf. destruct K as [|p K']; [exfalso; cbn [st fst] in Hd; lia|].
    destruct (Nat.leb_spec 1 p) as [Hp|Hp].
    + rewrite rev_append_rev. apply (TURN K' [p - 1; d - 2]); cbn [rev app length dsum].
      * split; [apply AK_turn; assumption|]. rewrite st_turn by assumption. exact HD'.
      * apply st_turn; assumption.
      * lia.
      * lia.
      * intros k [T1 T2] _ (S1 & S2 & S3). split; [|exact S3]. repeat split; [intros; specialize (S2 ltac:(assumption) ltac:(cbn [length] in *; lia)); lia|intros X Y; specialize (T1 X Y); lia|exact T2].
    + assert (p = 0) by lia. subst p. destruct K' as [|pp K'']; [exfalso; cbn [st step fst snd] in Hd; lia|].
      destruct (Nat.leb_spec d 3) as [Hd3|Hd4].
      * apply (GO ((d - 2) :: 1 :: S pp :: K'')); [apply AK_carry; assumption|apply st_carry; assumption|reflexivity|cbn [dsum]; lia|].
        intros k [T1 _] [_ B] (_ & _ & _ & _ & S). split; [split; lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
        split; [lia|]. split; [|exact S]. intros X Y. specialize (T1 X ltac:(lia)). lia.
      * rewrite rev_append_rev. apply (TURN K'' [S pp; 0; d - 4]); cbn [rev app length dsum].
        -- split; [apply AK_ct; assumption|]. rewrite st_ct by assumption. exact HD'.
        -- apply st_ct; assumption.
        -- lia.
        -- lia.
        -- intros k [T1 T2] _ (_ & _ & _ & _ & S). split; [|exact S]. split; [|split; [lia|split; [|exact T2]]]; intros X Y.
           ++ specialize (T1 X ltac:(cbn [length] in Y; lia)). lia.
           ++ specialize (T1 X Y). lia.
Qed.
