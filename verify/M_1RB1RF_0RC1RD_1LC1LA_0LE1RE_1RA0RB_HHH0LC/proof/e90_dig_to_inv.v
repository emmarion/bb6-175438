(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List ZArith Lia.
From L3 Require Import c0_to_c0_closure.
From L3 Require lin3k_phi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e90_dig.
Import lin3r_round lin3t_round lin3k_phi.
Inductive dres := DTurn (D' : list nat) | DEnd (K : list nat) | DFail.
Fixpoint dsc (K D : list nat) : dres :=
  match D with
  | [] => DEnd K
  | d :: D' =>
    if d <=? 1 then dsc (d :: K) D' else
    match K with
    | p :: K' =>
      if 1 <=? p then DTurn (rev K' ++ (p - 1) :: (d - 2) :: D')
      else match K' with
           | pp :: K'' => if d <=? 3 then dsc ((d - 2) :: 1 :: S pp :: K'') D'
                          else DTurn (rev K'' ++ S pp :: 0 :: (d - 4) :: D')
           | [] => DFail
           end
    | [] => DFail
    end
  end.
Definition dround (D : list nat) : option (list nat * nat) :=
  match dsc [] D with
  | DTurn D' => Some (D', 0)
  | DEnd (S f :: K) => Some (rev (f :: K), 2)
  | DEnd (0 :: b :: K) => Some (rev (0 :: S b :: K), 4)
  | _ => None
  end.
Definition stkL (K : list nat) : list nat := map (fun x => 2 + x) K ++ [3].
Lemma stkL_stk K : stkL K = stk (1 :: rev K).
Proof.
  unfold stkL, stk. cbn [map rev]. rewrite map_rev, rev_involutive. f_equal.
  apply map_ext. intro a. lia.
Qed.
Lemma walk_stkL K W : nz W = true -> walk (stkL K) W = Some (enc (2 :: rev K) ++ tl0 W).
Proof. intro H. rewrite stkL_stk, walk_stk by (discriminate || exact H). reflexivity. Qed.
Lemma walk_turn K p R Dr : R = enc Dr -> walk (stkL K) (repeat Tp p ++ T1 :: R) = Some (enc (2 :: rev K ++ p :: Dr)).
Proof.
  intros ->. replace (repeat Tp p ++ T1 :: enc Dr) with (dt (S p) ++ enc Dr) by (cbn [dt]; rewrite <- app_assoc; reflexivity).
  rewrite walk_stkL by apply nz_dt. rewrite tl0_dt. f_equal.
  change (2 :: rev K ++ p :: Dr) with ((2 :: rev K) ++ p :: Dr). rewrite enc_app. reflexivity.
Qed.
Lemma dsc_sw : forall D K,
  match dsc K D with
  | DEnd K' => sweepE (stkL K) (enc D) = End (stkL K')
  | DTurn D' => exists K1 W, sweepE (stkL K) (enc D) = Turn K1 W /\ walk K1 W = Some (enc (2 :: D'))
  | DFail => True
  end.
Proof.
  induction D as [|d D' IH]; intro K; [reflexivity|].
  destruct d as [|[|[|[|e]]]].
  - exact (IH (0 :: K)).
  - exact (IH (1 :: K)).
  -  destruct K as [|[|p] K']; [exact I| |].
    + destruct K' as [|pp K'']; [exact I|]. exact (IH (0 :: 1 :: S pp :: K'')).
    + cbn [dsc Nat.leb Nat.sub]. exists (stkL K'), (repeat Tp p ++ T1 :: enc (0 :: D')). split.
      * cbn [stkL map app enc dt repeat sweepE Nat.add Nat.leb Nat.sub]. rewrite ?Nat.sub_0_r. reflexivity.
      * rewrite Nat.sub_0_r. apply walk_turn. reflexivity.
  -  destruct K as [|[|p] K']; [exact I| |].
    + destruct K' as [|pp K'']; [exact I|]. exact (IH (1 :: 1 :: S pp :: K'')).
    + cbn [dsc Nat.leb Nat.sub]. exists (stkL K'), (repeat Tp p ++ T1 :: enc (1 :: D')). split.
      * cbn [stkL map app enc dt repeat sweepE Nat.add Nat.leb Nat.sub]. rewrite ?Nat.sub_0_r. reflexivity.
      * rewrite Nat.sub_0_r. apply walk_turn. reflexivity.
  -  destruct K as [|[|p] K']; [exact I| |].
    + destruct K' as [|pp K'']; [exact I|]. cbn [dsc Nat.leb Nat.sub]. destruct e as [|e].
      * exists (stkL (S pp :: K'')), (repeat Tp 0 ++ T1 :: enc (0 :: D')). split; [reflexivity|].
        rewrite (walk_turn (S pp :: K'') 0 (enc (0 :: D')) (0 :: D') eq_refl). cbn [rev]. rewrite <- app_assoc. reflexivity.
      * exists (stkL (S pp :: K'')), (repeat Tp 0 ++ T1 :: enc (S e :: D')). split.
        { cbn [stkL map app enc dt repeat sweepE Nat.add Nat.leb Nat.sub Nat.eqb]. rewrite <- ?app_assoc. reflexivity. }
        rewrite (walk_turn (S pp :: K'') 0 (enc (S e :: D')) (S e :: D') eq_refl). cbn [rev]. rewrite <- app_assoc. reflexivity.
    + cbn [dsc Nat.leb Nat.sub]. exists (stkL K'), (repeat Tp p ++ T1 :: enc (S (S e) :: D')). split.
      * cbn [stkL map app enc dt repeat sweepE Nat.add Nat.leb Nat.sub]. rewrite ?Nat.sub_0_r, <- ?app_assoc. reflexivity.
      * rewrite Nat.sub_0_r. apply walk_turn. reflexivity.
Qed.
Theorem dround_sound D D' c T : T = tE \/ T = t1 -> dround D = Some (D', c) ->
  roundT (enc (2 :: D)) T = Some (enc (2 :: D'), T, c).
Proof.
  intros HT H. unfold dround in H. pose proof (dsc_sw D []) as HS.
  change (enc (2 :: D)) with (Tp :: T1 :: enc D). cbn [roundT]. change [3] with (stkL []).
  destruct (dsc [] D) as [D1|K|]; [| |discriminate].
  - injection H as <- <-. destruct HS as (K1 & W & -> & ->). reflexivity.
  - rewrite HS. destruct K as [|[|f] K1]; [discriminate| |].
    + destruct K1 as [|b K2]; [discriminate|]. injection H as <- <-.
      assert (HE : endT (stkL (0 :: b :: K2)) T = Some (stkL (S b :: K2), [T1], T, 4)) by (destruct HT as [->| ->]; reflexivity).
      rewrite HE. pose proof (walk_turn (S b :: K2) 0 [] [] eq_refl) as HW. cbn [repeat app] in HW. rewrite HW. reflexivity.
    + injection H as <- <-.
      assert (HE : endT (stkL (S f :: K1)) T = Some (stkL K1, repeat Tp f ++ [T1], T, 2)).
      { destruct HT as [->| ->]; cbn [stkL map app endT Nat.add Nat.leb Nat.sub]; rewrite ?Nat.sub_0_r; reflexivity. }
      rewrite HE. rewrite (walk_turn K1 f [] [] eq_refl). reflexivity.
Qed.
End lin3e90_dig.

Module lin3e90_inv.
Import lin3e90_dig.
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
End lin3e90_inv.
