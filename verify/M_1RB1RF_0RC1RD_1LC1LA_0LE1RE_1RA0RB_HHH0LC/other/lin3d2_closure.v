From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round.
From Coq Require Import List Arith Lia NArith.
Import ListNotations.
Local Open Scope nat_scope.
Lemma wstep_app t R Z : R <> [] -> wstep t (R ++ Z) = wstep t R ++ Z.
Proof. intro H. destruct R as [|x R]; [congruence|]. unfold wstep. destruct x; cbn; rewrite <- app_assoc; reflexivity. Qed.
Lemma walk_app L : forall R Z, R <> [] -> walk L (R ++ Z) = option_map (fun Y => Y ++ Z) (walk L R).
Proof.
  induction L as [|t L IH]; intros R Z HR; [reflexivity|]. cbn [walk].
  replace (lin3r_round.nz (R ++ Z)) with (lin3r_round.nz R) by (destruct R as [|[] R]; [congruence | reflexivity ..]).
  destruct (andb (2 <=? t) (lin3r_round.nz R)); [|reflexivity].
  rewrite wstep_app by exact HR. apply IH. unfold wstep. destruct (t - 2); discriminate.
Qed.
Lemma rt_c4 X T Y T' c : (T = tE \/ T = t1) -> roundT X T = Some (Y, T', c) -> 2 < c ->
  exists W s K, X = Tp :: T1 :: W /\ sweepE [3] W = End (2 :: s :: K) /\ walk (S s :: K) [T1] = Some Y /\
    T' = T /\ c = 4.
Proof.
  intros HT HR Hc. unfold roundT in HR. destruct X as [|[] [|[] W]]; try discriminate.
  destruct (sweepE [3] W) as [K W' | K |] eqn:Hs; try discriminate.
  - destruct (walk K W'); inversion HR; subst; lia.
  - destruct (endT K T) as [[[[K' W'] T''] c']|] eqn:He; try discriminate.
    destruct (walk K' W') as [Y'|] eqn:Hw; try discriminate. inversion HR; subst Y' T'' c'.
    destruct K as [|t K]; [destruct HT as [-> | ->]; discriminate|].
    destruct HT as [-> | ->]; cbn [endT] in He;
    (destruct (3 <=? t) eqn:H3; [inversion He; subst; lia|]);
    (destruct (t =? 2) eqn:H2; [|discriminate]); apply Nat.eqb_eq in H2; subst t;
    (destruct K as [|s K]; [discriminate|]); inversion He; subst;
    exists W, s, K; repeat split; auto.
Qed.
