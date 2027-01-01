(* The digits of a register, the round that lowers its index by one, and the tape after index 0. *)
From L3 Require sweep_round.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require sweep_tape.
Import sweep_tape sweep_round.
From Coq Require Import List Arith Lia ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Definition dt (d : nat) : list rt := match d with 0 => [T0] | S k => repeat Tp k ++ [T1] end.
Fixpoint enc (D : list nat) : list rt := match D with [] => [] | d :: D' => dt d ++ enc D' end.
Lemma enc_app A B : enc (A ++ B) = enc A ++ enc B.
Proof. induction A as [|a A IH]; cbn; [reflexivity|]. rewrite IH, app_assoc. reflexivity. Qed.
Definition inc_head (D : list nat) : list nat := match D with [] => [] | d :: D' => S d :: D' end.
Definition addLast (c : bool) (D : list nat) : list nat :=
  if c then match rev D with [] => [] | x :: Rr => rev Rr ++ [S x] end else D.
Lemma addLast_snoc c D x : addLast c (D ++ [x]) = D ++ [if c then S x else x].
Proof. destruct c; cbn; [|reflexivity]. rewrite rev_app_distr. cbn. rewrite rev_involutive. reflexivity. Qed.
Lemma addLast_app c D E : E <> [] -> addLast c (D ++ E) = D ++ addLast c E.
Proof.
  intro HE. destruct E as [|e E] using rev_ind; [congruence|].
  rewrite app_assoc, !addLast_snoc, app_assoc. reflexivity.
Qed.
Definition stk (D : list nat) : list nat := rev (map (fun x => x + 2) D).
Inductive ps := pA | pB | pBp | pC | pD | pDp.
Lemma ps_eq_dec (x y : ps) : {x = y} + {x <> y}.
Proof. decide equality. Qed.
Definition pdig (x : ps) : list nat :=
  match x with pA => [1;0] | pB => [1;1] | pBp => [1;2] | pC => [0;0] | pD => [0;1] | pDp => [0;2] end.
Fixpoint dg (w : list ps) : list nat := match w with [] => [] | x :: w' => pdig x ++ dg w' end.
(* The cells of a register on the tape: the head digits Hd and the word X. *)
Definition regP (Hd : list nat) (X : list ps) : list rt := enc ((2 :: Hd) ++ dg X ++ [0]).
Definition pinc (x : ps) : ps := match x with pA => pB | pB => pBp | pC => pD | pD => pDp | y => y end.
Definition pre (x : ps) : ps := match x with pDp => pA | y => y end.
Definition cy (x : ps) : bool := match x with pDp => true | _ => false end.
Lemma dg_app u v : dg (u ++ v) = dg u ++ dg v.
Proof. induction u as [|x u IH]; cbn; [reflexivity|]. rewrite IH, app_assoc. reflexivity. Qed.
Fixpoint rndc (cin : bool) (w : list ps) : list ps * bool * bool :=
  match w with
  | [] => ([], cin, true)
  | x :: w' =>
      match x with
      | pBp => (pC :: w', false, false)
      | _ => let '(w'', c, e) := rndc cin w' in ((if c then pinc (pre x) else pre x) :: w'', cy x, e)
      end
  end.
Definition rnd (w : list ps) := rndc true w.
Lemma stk_snoc D x : stk (D ++ [x]) = (x + 2) :: stk D.
Proof. unfold stk. rewrite map_app, rev_app_distr. reflexivity. Qed.
Lemma inc_head_addLast c a H Y : inc_head (addLast c (a :: H) ++ Y) = addLast c (S a :: H) ++ Y.
Proof.
  destruct c; [|reflexivity].
  destruct H as [|h H] using rev_ind; [reflexivity|].
  replace (a :: H ++ [h]) with ((a :: H) ++ [h]) by reflexivity.
  replace (S a :: H ++ [h]) with ((S a :: H) ++ [h]) by reflexivity.
  rewrite !addLast_snoc. reflexivity.
Qed.
Lemma inc_head_app X Y : X <> [] -> inc_head (X ++ Y) = inc_head X ++ Y.
Proof. destruct X; [congruence | reflexivity]. Qed.
Lemma rndc_cons cin x w : x <> pBp ->
  rndc cin (x :: w) =
  let '(w', c, e) := rndc cin w in ((if c then pinc (pre x) else pre x) :: w', cy x, e).
Proof. intro Hx. destruct x; try congruence; reflexivity. Qed.
Lemma rndc_cat u v cin :
  rndc cin (u ++ v) =
  let '(v', cv, ev) := rndc cin v in
  let '(u', cu, eu) := rndc cv u in (u' ++ (if eu then v' else v), cu, eu && ev).
Proof.
  induction u as [|x u IH]; cbn [app].
  - destruct (rndc cin v) as [[v' c] e]. reflexivity.
  - destruct (ps_eq_dec x pBp) as [->|Hx].
    + destruct (rndc cin v) as [[v' c] e]. reflexivity.
    + rewrite rndc_cons, IH by exact Hx. destruct (rndc cin v) as [[v' c] e].
      rewrite rndc_cons by exact Hx. destruct (rndc c u) as [[u' cu] eu]. reflexivity.
Qed.
Lemma rndc_end cin w : ~ In pBp w -> snd (rndc cin w) = true.
Proof.
  induction w as [|x w IH]; [reflexivity|]. intro Hb.
  rewrite rndc_cons by (intro; apply Hb; left; congruence).
  specialize (IH ltac:(intro; apply Hb; right; assumption)).
  destruct (rndc cin w) as [[w' c] e]. exact IH.
Qed.
Lemma rndc_app u : ~ In pBp u -> forall cin v,
  rndc cin (u ++ v) = let '(v', c, e) := rndc cin v in let '(u', c', _) := rndc c u in (u' ++ v', c', e).
Proof.
  intros Hb cin v. rewrite rndc_cat. destruct (rndc cin v) as [[v' c] e].
  pose proof (rndc_end c u Hb) as H. destruct (rndc c u) as [[u' c'] e']. cbn [snd] in H. subst. reflexivity.
Qed.
Lemma rndc_split u v cin : ~ In pBp u ->
  rndc cin (u ++ pBp :: v) = let '(u1, c1, _) := rndc false u in (u1 ++ pC :: v, c1, false).
Proof. intro H. rewrite (rndc_app u H). reflexivity. Qed.
Lemma inc_pair c x D : x <> pBp ->
  addLast c (D ++ pdig (pre x)) = D ++ pdig (if c then pinc (pre x) else pre x).
Proof.
  intro Hx. rewrite addLast_app by (destruct x; discriminate).
  destruct c, x; try congruence; reflexivity.
Qed.
Lemma bfree_or_split w : ~ In pBp w \/ exists u v, w = u ++ pBp :: v /\ ~ In pBp u.
Proof.
  induction w as [|x w IH]; [left; intros []|].
  destruct (ps_eq_dec x pBp) as [->|Hx].
  - right. exists (@nil ps), w. split; [reflexivity | intros []].
  - destruct IH as [IH | (u & v & -> & Hu)].
    + left. intros [H|H]; [congruence | contradiction].
    + right. exists (x :: u), v. split; [reflexivity|]. intros [H|H]; [congruence | contradiction].
Qed.
Fixpoint Lp (p : nat) : nat := match p with O => 1 | S p' => 4 * Lp p' + 1 end.
Lemma Lp_pos p : 1 <= Lp p.
Proof. induction p; cbn; lia. Qed.
Lemma rnd_cons x w : x <> pBp ->
  rnd (x :: w) = ((if snd (fst (rnd w)) then pinc (pre x) else pre x) :: fst (fst (rnd w)), cy x, snd (rnd w)).
Proof. intro Hx. unfold rnd. rewrite rndc_cons by exact Hx. destruct (rndc true w) as [[? ?] ?]; reflexivity. Qed.
Definition plo (x : ps) : nat := match x with pA | pC => 0 | pB | pD => 1 | _ => 2 end.
Definition phi_ (x : ps) : nat := match x with pA | pB | pBp => 1 | _ => 0 end.
Definition tailOf (lo : nat) : tailT := match lo with O => t11 | 1 => t011 | _ => t0011 end.
Definition vbody (H : list nat) (w : list ps) : list nat := 2 :: H ++ dg (removelast w) ++ [phi_ (last w pA)].
Definition vtail (w : list ps) : tailT := tailOf (plo (last w pA)).
Lemma pdig_hl x : pdig x = [phi_ x; plo x].
Proof. destruct x; reflexivity. Qed.
Lemma removelast_snoc {A} (u : list A) x : removelast (u ++ [x]) = u.
Proof. apply removelast_last. Qed.
Lemma last_snoc {A} (u : list A) x d : last (u ++ [x]) d = x.
Proof. apply last_last. Qed.
(* A register is a digit head, a word and an ending: a last digit 0
   before the tail T, or the low digit of the last pair in the tail. *)
Definition regD (en : option tailT) (D : list nat) (w : list ps) : list nat * tailT :=
  match en with
  | Some T => (D ++ dg w ++ [0], T)
  | None => (D ++ dg (removelast w) ++ [phi_ (last w pA)], vtail w)
  end.
Definition endingOK (en : option tailT) (P : nat) : Prop :=
  match en with Some T => T = tE \/ T = t1 | None => 1 <= P end.
