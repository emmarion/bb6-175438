From BusyCoq Require BB62 TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3r_rules lin3b1_jump lin3b2_rle lin3b2_sim lin3s3_ret lin3s11_tape lin3s14_ltape lin3s14_lmove lin3s14_rsim lin3s14_rmac1 lin3s16_ctrain lin3s17_sim lin3s17_cross lin3s17_fast lin3s17_place lin3s18_place lin3s19_end lin3s21_fold lin3e46_reach lin3e47_frame lin3c6_fast.
From Coq Require Import List Arith NArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Definition limS : N := 8589934592.
Definition dspE (j : N) : lsmac := fun x =>
  match moveW 64 limS x with
  | Some (j', r) => if (N.of_nat j' =? j)%N then Some r else None
  | None => None
  end.
Lemma dspE_sound j : LSound (dspE j).
Proof.
  intros x y k. unfold dspE. destruct (moveW 64 limS x) as [[j' [y' k']]|] eqn:E; [|discriminate].
  destruct (N.of_nat j' =? j)%N; [|discriminate]. intro H. injection H as <- <-. exact (moveW_sound _ _ _ _ _ _ E).
Qed.
Definition evm (f : lscfg -> option (lscfg * nat)) : lsmac := fun x => match f x with Some (y, _) => Some (y, 0%N) | None => None end.
Lemma evm_sound f : (forall x y k, f x = Some (y, k) -> sdenL x -[tm]->* sdenL y) -> LSound (evm f).
Proof.
  intros Hf x y k. unfold evm. destruct (f x) as [[y' k']|] eqn:E; [|discriminate]. intro H. injection H as <- <-.
  apply ev_LB. exact (Hf _ _ _ E).
Qed.
Definition placeOutT (P : nat) (Y g : N) (L0 Rt : list run) (Z : list titem) : lscfg :=
  (((C, stackN [2; Y]%N ++ L0, S1, [(S0, (6 * LpN P + 2)%N); (S1, 6%N)]),
    TReg (P - 1) (P - 1) :: TRun (S0, 6%N) :: TRun (S1, 12%N) :: TRun (S0, 1%N) :: TRun (S1, 2%N) :: finT foldMin (foldR foldMin ((S0, g) :: Rt) Z)), []).
Lemma placeT_den P Y g L0 Rt Z :
  sdenL (placeOutT P Y g L0 Rt Z) = sdenL (((C, stackN [2; Y]%N ++ L0, S1, placeRuns P g Rt), Z), []).
Proof.
  unfold placeOutT. rewrite !sdenL_eq. f_equal. f_equal.
  cbn [matI]. rewrite finT_mat, foldR_mat, <- !den_app. f_equal.
  unfold placeRuns. cbn [app]. rewrite <- !app_assoc. cbn [app]. reflexivity.
Qed.
Definition placeMoveT (x : lscfg) : option (lscfg * nat) :=
  match canonArrS x with
  | Some (S P, s, n, G, L0, Rt, Z) =>
    if ((1 <=? P) && (P <=? 70000) && (foldMin <=? P - 1))%nat then
      match placeBf P s G with
      | Some g => Some (placeOutT P (6 + 3 * s + n)%N g L0 Rt Z, P)
      | None => None
      end
    else None
  | _ => None
  end.
Theorem placeMoveT_sound x y k : placeMoveT x = Some (y, k) -> sdenL x -[tm]->* sdenL y.
Proof.
  unfold placeMoveT. destruct (canonArrS x) as [[[[[[[q s] n] G] L0] Rt] Z]|] eqn:EA; [|discriminate].
  destruct q as [|P]; [discriminate|].
  destruct ((1 <=? P) && (P <=? 70000) && (foldMin <=? P - 1))%nat eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [Eb _].
  destruct (placeBf P s G) as [g|] eqn:Eg; [|discriminate]. intro H. injection H as <- <-.
  rewrite placeT_den. apply (placeMove_sound x _ P). unfold placeMove. rewrite EA, Eb, Eg. reflexivity.
Qed.
Definition entD (j : N) : lsmac :=
  if (j =? 422)%N then fo (liftS try_resume13D_s)
  else if (j =? 404)%N then fo (liftS try_bcovf_s)
  else if (j =? 336)%N then fo (childLRT 4)
  else if (j =? 498)%N then fo (liftS fbS)
  else if ((1000000 <=? j) && (j <? 2000000))%N then fo (evm crossMoveF)
  else if ((2000000 <=? j) && (j <? 3000000))%N then orF (fo (evm placeMoveT)) (fo (evm placeMove))
  else if ((5000000 <=? j) && (j <? 6000000))%N then fo (evm placeMoveS)
  else noneL.
Lemma entD_sound j : LSound (entD j).
Proof.
  unfold entD.
  repeat match goal with |- LSound (if ?b then _ else _) => destruct b end; try apply fo_sound.
  - apply liftS_sound. exact try_resume13D_s_sound.
  - apply liftS_sound. exact try_bcovf_s_sound.
  - apply childLRT_sound.
  - apply liftS_sound. exact fbS_sound.
  - apply evm_sound. exact crossMoveF_sound.
  - apply orF_sound; apply fo_sound; apply evm_sound; [exact placeMoveT_sound|exact placeMove_sound].
  - apply evm_sound. exact placeMoveS_sound.
  - exact noneL_sound.
Qed.
Definition entS (j : N) : lsmac := fun x =>
  match entH 64 j x with
  | Some r => Some r
  | None => match entD j x with Some r => Some r | None => dspE j x end
  end.
Lemma entS_sound j : LSound (entS j).
Proof.
  intros x y k. unfold entS. destruct (entH 64 j x) as [r|] eqn:E.
  - intro H. injection H as ->. rewrite entH_eq in E. exact (proj1 (ent_FM 64 j) _ _ _ E).
  - destruct (entD j x) as [r|] eqn:E2; [|apply dspE_sound]. intro H. injection H as ->. exact (entD_sound j _ _ _ E2).
Qed.
