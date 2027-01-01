(* The train that a register leaves when it dies: a marker in front of every gap, one of three ends, and how the head walks back over it. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List ZArith Lia.
From L3 Require register_climb register_jump register_round register_view tape_walk.
Import register_round register_jump register_climb tape_walk register_view.
Local Open Scope nat_scope.
(* The four words that stand in a row: a marker between two gaps, and the
   three ends of a train. A dying register leaves Long or Short, which tells
   its tail, and a vertical one leaves Wide. *)
Definition Dd : list Sym := [S1;S1;S1;S1;S1;S1;S1;S1;S1;S1;S1;S1;S0;S1;S1].
Definition Db : list Sym := [S1;S1;S1;S1;S1;S1;S0;S1;S1;S1;S1;S1;S1;S1].
Definition Dv : list Sym := [S1;S1;S1;S0;S1;S1;S1;S1;S1;S1].
Inductive word := Mark | Long | Short | Wide.
Definition cells w := match w with Mark => tape_walk.mk6 | Long => Dd | Short => Db | Wide => Dv end.
Fixpoint trainR (Hs : list nat) (r : side) : side :=
  match Hs with [] => r | H :: Hs' => mk6 *> [S0]^^H *> trainR Hs' r end.
(* The gaps of the train that a register of size q leaves. *)
Fixpoint dts (q : nat) : list nat := match q with O => [] | S q' => 6 * Lp q' :: dts q' end.
(* What a register of size q leaves when it dies: a marker in front of every
   gap, then the end w and g blanks. The head stops at a tape that has one
   marker less, the first: that is the open train. *)
Definition train (w : word) (q g : nat) (r : side) : side := trainR (dts q) (cells w *> [S0]^^g *> r).
Definition openTrain (w : word) (q g : nat) (r : side) : side := [S0]^^(6 * Lp q) *> train w q g r.
Lemma train_S w q g r : train w (S q) g r = tape_walk.mk6 *> openTrain w q g r.
Proof. reflexivity. Qed.
Lemma open_train w q g r : 1 <= q -> tape_walk.mk6 *> openTrain w (q - 1) g r = train w q g r.
Proof. destruct q as [|q]; [lia|]. intros _. rewrite train_S. replace (S q - 1) with q by lia. reflexivity. Qed.
Lemma train_zeros w q a b r : train w q (a + b) r = train w q a ([S0]^^b *> r).
Proof. unfold train. rewrite lpow_add, Str_app_assoc. reflexivity. Qed.
Local Open Scope N_scope.
Fixpoint dtsN (p : nat) : list N := match p with O => [] | S p' => 6 * register_jump.LpN p' :: dtsN p' end.
Lemma dtsN_S q : dtsN (S q) = (6 * LpN q)%N :: dtsN q.
Proof. cbn [dtsN]. reflexivity. Qed.
Lemma dts_dtsN p : map N.to_nat (dtsN p) = dts p.
Proof.
  induction p as [|p IH]; [reflexivity|]. rewrite dtsN_S. cbn [dts map]. rewrite IH, LpN_eq. f_equal. lia.
Qed.
Lemma trainR_S p r : trainR (dts (S p)) r = tape_walk.mk6 *> [S0]^^(N.to_nat (6 * LpN p)) *> trainR (dts p) r.
Proof. rewrite <- !dts_dtsN, dtsN_S. reflexivity. Qed.
Local Open Scope nat_scope.
Lemma trainR_app A B r : trainR (A ++ B) r = trainR A (trainR B r).
Proof. induction A as [|H A IH]; [reflexivity|]. cbn [app trainR]. rewrite IH. reflexivity. Qed.
(* Marks that were pushed one after the other come back as a train. *)
Lemma returned_train Hs g v : forall h K, returned (rev_append (h :: Hs) K) ([S0]^^g *> v) = returned K ([S0]^^(N.to_nat h) *> trainR (map N.to_nat Hs ++ [g]) v).
Proof. induction Hs as [|a Hs IH]; intros h K; [reflexivity|]. exact (IH a (h :: K)). Qed.
