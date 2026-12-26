From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round.
From Coq Require Import List Arith Lia ZArith Bool.
Import ListNotations.
Fixpoint bodyA (w : list rt) : bool :=
  match w with
  | [] => true
  | T0 :: w' => bodyA w'
  | T1 :: w' => bodyA w'
  | Tp :: w' => match w' with [] => false | _ => bodyA w' end
  end.
Definition LangA (X : list rt) : bool := match X with Tp :: T1 :: w => bodyA w | _ => false end.
Lemma bodyA_rep m w : bodyA w = true -> bodyA (repeat Tp m ++ T1 :: w) = true.
Proof. induction m as [|m IH]; intro H; [exact H|]. cbn [repeat app bodyA]. destruct m; exact (IH H). Qed.
Lemma bodyA_tail x w : bodyA (x :: w) = true -> bodyA w = true.
Proof. destruct x; cbn [bodyA]; auto. destruct w; [discriminate | auto]. Qed.
