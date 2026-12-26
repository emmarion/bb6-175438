From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e134_tok lin3e134_pat lin3e134_end.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition vSW (c PKz x W' : Z) : option nat :=
  if p2 (x + 2) <=? 22185 * c * W' then None
  else Some (Z.to_nat (PKz - (x - Elean (p2 (x + 2) - 22185 * c * W') + 1) / 2)).
Definition entB (c PKz x' : Z) (m : nat) (o : option nat) (W : Z) : bool :=
  (7395 * c * W <? p2 (x' + 8 * Z.of_nat m)) && negb (7395 * c * (1021 * W) <? p2 (x' + 8 * Z.of_nat (m + 1))) &&
  oeq o (vSW c PKz (x' + 8 * Z.of_nat (m + 1)) (1021 * W)).
Definition roomb (PKz : Z) (n m : nat) (o : option nat) : bool :=
  (S m <? n)%nat || match o with None => true | Some K => Z.of_nat K + 2 <=? PKz end.
Fixpoint chkW (c PKz x : Z) (n : nat) (l : list (nat * option nat * Z)) : bool :=
  match l with
  | [] => true
  | (m, o, W) :: tl =>
      (1 <=? m)%nat && (m <? n)%nat && entB c PKz (x - 8) m o W && roomb PKz n m o &&
      match tl with
      | [] => W =? 1021 ^ Z.of_nat m
      | (m2, _, W2) :: _ => (m2 <=? m)%nat && (W =? W2 * 1021 ^ Z.of_nat (m - m2))
      end && chkW c PKz (x - 8) (m + 1) tl
  end.
Lemma entB_eq c PKz x' m o W : W = 1021 ^ Z.of_nat m ->
  entB c PKz x' m o W = cB c (x' + 8 * Z.of_nat m) m && negb (cB c (x' + 8 * Z.of_nat (m + 1)) (m + 1)) &&
                        oeq o (vS c PKz (x' + 8 * Z.of_nat (m + 1)) (m + 1)).
Proof.
  intro EW. assert (EW' : 1021 * W = 1021 ^ Z.of_nat (m + 1)).
  { rewrite EW. replace (Z.of_nat (m + 1)) with (Z.of_nat m + 1) by lia. rewrite Z.pow_add_r by lia. ring. }
  unfold entB, vSW, cB, vS, fB, dep. rewrite !p2_pow, EW'. rewrite EW. reflexivity.
Qed.
Theorem chkW_ok c PKz : forall l x n, chkW c PKz x n l = true ->
  chkS c PKz x n (map fst l) = true /\ match l with (m, _, W) :: _ => W = 1021 ^ Z.of_nat m | [] => True end.
Proof.
  induction l as [|[[m o] W] tl IH]; intros x n H; [split; [reflexivity|exact I]|].
  cbn [chkW] in H.
  apply andb_prop in H as [H H6]. apply andb_prop in H as [H H5]. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3].
  apply andb_prop in H as [H1 H2].
  destruct (IH _ _ H6) as [IH1 IH2].
  assert (EW : W = 1021 ^ Z.of_nat m).
  { destruct tl as [|[[m2 o2] W2] tl']; [apply Z.eqb_eq in H5; exact H5|].
    apply andb_prop in H5 as [H5a H5b]. apply Nat.leb_le in H5a. apply Z.eqb_eq in H5b. rewrite H5b, IH2, <- Z.pow_add_r by lia.
    f_equal. lia. }
  split; [|exact EW].
  rewrite (entB_eq c PKz (x - 8) m o W EW) in H3.
  apply andb_prop in H3 as [H3 H3c]. apply andb_prop in H3 as [H3a H3b].
  cbn [map fst chkS]. cbv zeta. rewrite H1, H2, H3a, H3b, H3c. cbn [andb]. unfold roomb in H4. rewrite H4. cbn [andb]. exact IH1.
Qed.
Fixpoint upF (c x' : Z) (fuel a : nat) (W : Z) : nat * Z :=
  match fuel with
  | O => (a, W)
  | S f => if 7395 * c * (1021 * W) <? p2 (x' + 8 * Z.of_nat (S a)) then upF c x' f (S a) (1021 * W) else (a, W)
  end.
Fixpoint genR (c PKz x' : Z) (k a : nat) (W : Z) (acc : list (nat * option nat * Z)) : list (nat * option nat * Z) :=
  match k with
  | O => acc
  | S k' => let mW := upF c x' 8 a W in
            genR c PKz (x' + 8) k' (fst mW) (snd mW)
                 ((fst mW, vSW c PKz (x' + 8 * Z.of_nat (fst mW + 1)) (1021 * snd mW), snd mW) :: acc)
  end.
Definition endW (ka : nat) (ylast : Z) (k : nat) : list (nat * option nat * Z) :=
  genR (cqK ka) (2 * pK ka + 2) (2 * Z.of_nat ka + ylast) k 0 1 [].
