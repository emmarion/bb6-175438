From L3 Require Import e0_to_e0_fastphi.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require lin3k_phi lin3b1_jump lin3s7_blk.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3z04_blk.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
(* the word map of the tape register in two passes over the base-4 digits of the index.
   The letters of phi(P, rho) are the base-4 digits of T = 3 rho + 1 (lin3z04_blk).  Here T is never built: the digits of 3 q + c are read from the bits
   of q with a carry c (cnt, bld, bldD).  Range test and the split of the odd family (s <= L or s > L, L = LpN P) are read off the digit left over at the
   top, because 3 L + 1 = 4 ^ (P + 1); so no copy of L is built either. *)
Notation capC := 1073741824.
(* ---------- unary to binary, sixteen at a time ---------- *)
Fixpoint ofn16 (n : nat) (a : N) {struct n} : N :=
  match n with
  | S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S n'))))))))))))))) => ofn16 n' (N.succ a)
  | _ => 16 * a + N.of_nat n
  end.
Definition ofn (n : nat) : N := ofn16 n 0.
Lemma ofn16_ok : forall n a, ofn16 n a = 16 * a + N.of_nat n.
Proof.
  fix IH 1. intros n a.
  do 16 (destruct n as [|n]; [reflexivity|]). cbn [ofn16]. rewrite IH. lia.
Qed.
Lemma ofn_eq n : ofn n = N.of_nat n.
Proof. unfold ofn. rewrite ofn16_ok. lia. Qed.

(* ---------- digits of a number, lowest first ---------- *)
Fixpoint digs (n : nat) (t : N) : list N := match n with O => [] | S n' => let '(d, t') := dsplit t in d :: digs n' t' end.
Fixpoint lft (n : nat) (t : N) : N := match n with O => t | S n' => let '(_, t') := dsplit t in lft n' t' end.
Lemma dsplit_uniq d t' : d < 4 -> dsplit (4 * t' + d) = (d, t').
Proof.
  intro H. pose proof (dsplit_ok (4 * t' + d)) as E. destruct (dsplit _) as [a b]. destruct E as [E Ha]. f_equal; lia.
Qed.
Lemma digs_S n d t' : d < 4 -> digs (S n) (4 * t' + d) = d :: digs n t'.
Proof. intro H. cbn [digs]. rewrite (dsplit_uniq _ _ H). reflexivity. Qed.
Lemma lft_S n d t' : d < 4 -> lft (S n) (4 * t' + d) = lft n t'.
Proof. intro H. cbn [lft]. rewrite (dsplit_uniq _ _ H). reflexivity. Qed.
Lemma digs0 n : digs n 0 = repeat 0 n.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [digs dsplit repeat]. rewrite IH. reflexivity. Qed.
Lemma lft0 n : lft n 0 = 0.
Proof. induction n as [|n IH]; [reflexivity|exact IH]. Qed.
Lemma mk_val cap n : forall t w low acc,
  val (mk cap n t w low acc) + 4 ^ N.of_nat (n + length acc) * lft n t = val acc + 4 ^ N.of_nat (length acc) * t.
Proof.
  induction n as [|n IH]; intros t w low acc; [reflexivity|]. cbn [mk lft]. pose proof (dsplit_ok t) as E. destruct (dsplit t) as [d t'].
  destruct E as [E Hd]. specialize (IH t' (N.min cap (4 * w)) (N.min cap (low + d * w)) ((d, low) :: acc)). cbn [length val] in IH.
  replace (n + S (length acc))%nat with (S n + length acc)%nat in IH by lia. rewrite IH, E, Nat2N.inj_succ, N.pow_succ_r'. lia.
Qed.

(* ---------- the saturated letters ---------- *)
Definition ltr (d : N) : ps := match d with 0 => pD | 1 => pC | 2 => pB | _ => pA end.
Definition wt (d : N) : N := match d with 1 => 2 | 2 => 4 | _ => 3 end.
Fixpoint wts (l : list N) : N := match l with [] => 0 | d :: l' => wt d + wts l' end.
Lemma wt_le d : 2 <= wt d <= 4.
Proof. destruct d as [|[[]|[]|]]; cbn [wt]; lia. Qed.
Lemma wts_le l : 2 * N.of_nat (length l) <= wts l <= 4 * N.of_nat (length l).
Proof. induction l as [|d l IH]; [cbn; lia|]. cbn [wts length]. pose proof (wt_le d). lia. Qed.
Definition satl (cap : N) (l : list N) (acc : list (N * N)) : list (N * N) := rev_append (map (fun d => (d, cap)) l) acc.
Lemma mk_satl cap n : forall t w acc, mk cap n t w cap acc = satl cap (digs n t) acc.
Proof.
  induction n as [|n IH]; intros t w acc; [reflexivity|]. cbn [mk digs]. destruct (dsplit t) as [d t'].
  rewrite (N.min_l cap (cap + _)) by lia. rewrite IH. reflexivity.
Qed.
Lemma digs_len n : forall t, length (digs n t) = n.
Proof. induction n as [|n IH]; intro t; [reflexivity|]. cbn [digs]. destruct (dsplit t). cbn [length]. rewrite IH. reflexivity. Qed.
Lemma digs_lt n : forall t, Forall (fun d => d < 4) (digs n t).
Proof. induction n as [|n IH]; intro t; [constructor|]. cbn [digs]. pose proof (dsplit_ok t) as E. destruct (dsplit t). constructor; [apply E|apply IH]. Qed.
Lemma xw_step cap k d l o : d < 4 -> o + 8 <= cap -> xwalk (S k) ((d, cap) :: l) o = ltr d :: xwalk k l (o + wt d).
Proof.
  intros Hd H. cbn [xwalk]. replace (cap <? o) with false by (symmetry; apply N.ltb_ge; lia). cbv zeta.
  replace (cap - o =? 1) with false by (symmetry; apply N.eqb_neq; lia). replace (cap - o =? 0) with false by (symmetry; apply N.eqb_neq; lia).
  replace (cap - o =? 2) with false by (symmetry; apply N.eqb_neq; lia).
  assert (C : d = 0 \/ d = 1 \/ d = 2 \/ d = 3) by lia. destruct C as [-> |[-> |[-> | ->]]]; reflexivity.
Qed.
Lemma xw_satl cap l : forall k acc o, Forall (fun d => d < 4) l -> o + 4 * N.of_nat (length l) + 8 <= cap ->
  xwalk (length l + k) (satl cap l acc) o = rev_append (map ltr l) (xwalk k acc (o + wts l)).
Proof.
  induction l as [|d l IH] using rev_ind; intros k acc o HF H.
  - cbn [length Nat.add satl map rev_append wts]. rewrite N.add_0_r. reflexivity.
  - apply Forall_app in HF. destruct HF as [HF Hd]. inversion Hd as [|? ? Hd1 _]; subst. rewrite app_length in *. cbn [length] in *.
    unfold satl. rewrite !map_app, !rev_append_rev, !rev_app_distr. cbn [map rev app]. replace (length l + 1 + k)%nat with (S (length l + k)) by lia.
    rewrite xw_step by (assumption || lia). f_equal.
    pose proof (IH k acc (o + wt d) HF) as E. unfold satl in E. rewrite !rev_append_rev in E. rewrite E by (pose proof (wt_le d); lia).
    do 2 f_equal. assert (W : forall a, wts (a ++ [d]) = wts a + wt d) by (induction a as [|x a IA]; cbn [app wts]; [|rewrite IA]; lia). rewrite W. lia.
Qed.
Lemma cells_wts l : cellsW (map ltr l) + 2 * N.of_nat (length l) = wts l.
Proof.
  induction l as [|d l IH]; [reflexivity|]. cbn [map cellsW length wts]. assert (ccl (ltr d) + 2 = wt d) by (destruct d as [|[[]|[]|]]; reflexivity). lia.
Qed.
Lemma cellsW_rev a b : cellsW (rev_append a b) = cellsW a + cellsW b.
Proof. revert b. induction a as [|x a IH]; intro b; [reflexivity|]. cbn [rev_append cellsW]. rewrite IH. cbn [cellsW]. lia. Qed.

(* ---------- one pass over the bits of q: the digits of 3 q + c ---------- *)
Inductive cr := c0 | c1 | c2.
Definition crN (c : cr) : N := match c with c0 => 0 | c1 => 1 | c2 => 2 end.
Inductive sdf := Pp (n : nat) | Mm (n : nat).
Definition sdZ (d : sdf) : Z := match d with Pp n => Z.of_nat n | Mm n => (- Z.of_nat n)%Z end.
Notation inc d := (match d with Pp n => Pp (S n) | Mm O => Pp 1 | Mm (S n) => Mm n end).
Notation dec d := (match d with Mm n => Mm (S n) | Pp O => Mm 1 | Pp (S n) => Pp n end).
Definition crd (n : nat) (c : cr) (d : sdf) : sdf * option cr :=
  match n with O => (d, Some c) | S _ => (match c with c0 => d | c1 => dec d | c2 => inc d end, Some c0) end.
Fixpoint cnt (n : nat) (q : positive) (c : cr) (d : sdf) {struct n} : sdf * option cr :=
  match n with
  | O => (d, None)
  | S n' =>
    match q with
    | xO (xO q') => match c with c0 => cnt n' q' c0 d | c1 => cnt n' q' c0 (dec d) | c2 => cnt n' q' c0 (inc d) end
    | xI (xO q') => match c with c0 => cnt n' q' c0 d | c1 => cnt n' q' c1 d | c2 => cnt n' q' c1 (dec d) end
    | xO (xI q') => match c with c0 => cnt n' q' c1 (inc d) | c1 => cnt n' q' c1 d | c2 => cnt n' q' c2 d end
    | xI (xI q') => match c with c0 => cnt n' q' c2 (dec d) | c1 => cnt n' q' c2 (inc d) | c2 => cnt n' q' c2 d end
    | xH => match c with c0 => crd n' c0 d | c1 => crd n' c1 d | c2 => crd n' c1 (dec d) end
    | xO xH => match c with c0 => crd n' c1 (inc d) | c1 => crd n' c1 d | c2 => crd n' c2 d end
    | xI xH => match c with c0 => crd n' c2 (dec d) | c1 => crd n' c2 (inc d) | c2 => crd n' c2 d end
    end
  end.
Fixpoint zers {A} (x : A) (n : nat) (a : list A) : list A := match n with O => a | S n' => zers x n' (x :: a) end.
Definition brd (n : nat) (c : cr) (a : list ps) : list ps :=
  match n with O => a | S n' => zers pD n' (match c with c0 => pD | c1 => pC | c2 => pB end :: a) end.
Fixpoint bld (n : nat) (q : positive) (c : cr) (a : list ps) {struct n} : list ps :=
  match n with
  | O => a
  | S n' =>
    match q with
    | xO (xO q') => match c with c0 => bld n' q' c0 (pD :: a) | c1 => bld n' q' c0 (pC :: a) | c2 => bld n' q' c0 (pB :: a) end
    | xI (xO q') => match c with c0 => bld n' q' c0 (pA :: a) | c1 => bld n' q' c1 (pD :: a) | c2 => bld n' q' c1 (pC :: a) end
    | xO (xI q') => match c with c0 => bld n' q' c1 (pB :: a) | c1 => bld n' q' c1 (pA :: a) | c2 => bld n' q' c2 (pD :: a) end
    | xI (xI q') => match c with c0 => bld n' q' c2 (pC :: a) | c1 => bld n' q' c2 (pB :: a) | c2 => bld n' q' c2 (pA :: a) end
    | xH => match c with c0 => brd n' c0 (pA :: a) | c1 => brd n' c1 (pD :: a) | c2 => brd n' c1 (pC :: a) end
    | xO xH => match c with c0 => brd n' c1 (pB :: a) | c1 => brd n' c1 (pA :: a) | c2 => brd n' c2 (pD :: a) end
    | xI xH => match c with c0 => brd n' c2 (pC :: a) | c1 => brd n' c2 (pB :: a) | c2 => brd n' c2 (pA :: a) end
    end
  end.
(* the same, digit pairs of dg in place of letters *)
Fixpoint zerD (n : nat) (a : list nat) : list nat := match n with O => a | S n' => zerD n' (0%nat :: 1%nat :: a) end.
Definition brdD (n : nat) (c : cr) (a : list nat) : list nat :=
  match n with O => a | S n' => zerD n' (match c with c0 => 0%nat :: 1%nat :: a | c1 => 0%nat :: 0%nat :: a | c2 => 1%nat :: 1%nat :: a end) end.
Local Notation D0 a := (0%nat :: 1%nat :: a).
Local Notation D1 a := (0%nat :: 0%nat :: a).
Local Notation D2 a := (1%nat :: 1%nat :: a).
Local Notation D3 a := (1%nat :: 0%nat :: a).
Fixpoint bldD (n : nat) (q : positive) (c : cr) (a : list nat) {struct n} : list nat :=
  match n with
  | O => a
  | S n' =>
    match q with
    | xO (xO q') => match c with c0 => bldD n' q' c0 (D0 a) | c1 => bldD n' q' c0 (D1 a) | c2 => bldD n' q' c0 (D2 a) end
    | xI (xO q') => match c with c0 => bldD n' q' c0 (D3 a) | c1 => bldD n' q' c1 (D0 a) | c2 => bldD n' q' c1 (D1 a) end
    | xO (xI q') => match c with c0 => bldD n' q' c1 (D2 a) | c1 => bldD n' q' c1 (D3 a) | c2 => bldD n' q' c2 (D0 a) end
    | xI (xI q') => match c with c0 => bldD n' q' c2 (D1 a) | c1 => bldD n' q' c2 (D2 a) | c2 => bldD n' q' c2 (D3 a) end
    | xH => match c with c0 => brdD n' c0 (D3 a) | c1 => brdD n' c1 (D0 a) | c2 => brdD n' c1 (D1 a) end
    | xO xH => match c with c0 => brdD n' c1 (D2 a) | c1 => brdD n' c1 (D3 a) | c2 => brdD n' c2 (D0 a) end
    | xI xH => match c with c0 => brdD n' c2 (D1 a) | c1 => brdD n' c2 (D2 a) | c2 => brdD n' c2 (D3 a) end
    end
  end.
Definition sdOK (l : list N) (d d' : sdf) : Prop := (sdZ d' = sdZ d + Z.of_N (wts l) - 3 * Z.of_nat (length l))%Z.
Definition lfOK (u : N) (o : option cr) : Prop := match o with Some c => u = crN c | None => 3 <= u end.
Lemma wts_rep n : wts (repeat 0 n) = 3 * N.of_nat n.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [repeat wts wt]. rewrite IH. lia. Qed.
(* one digit: 3 q + c = 4 (3 q' + c') + d *)

Lemma crd_ok n c d : sdOK (digs n (crN c)) d (fst (crd n c d)) /\ lfOK (lft n (crN c)) (snd (crd n c d)).
Proof.
  destruct n as [|n]; [split; [unfold sdOK; cbn; lia|reflexivity]|].
  assert (E : crN c = 4 * 0 + crN c) by lia. rewrite E, digs_S, lft_S, digs0, lft0 by (destruct c; reflexivity).
  split; [|reflexivity]. unfold sdOK. cbn [wts length]. rewrite wts_rep, repeat_length. destruct c, d as [[|m]|[|m]]; cbn [crd fst crN wt sdZ]; lia.
Qed.
Lemma sd_cons x l d d1 d2 : (sdZ d1 = sdZ d + Z.of_N (wt x) - 3)%Z -> sdOK l d1 d2 -> sdOK (x :: l) d d2.
Proof. unfold sdOK. cbn [wts length]. lia. Qed.
Lemma cnt_ok n : forall q c d, sdOK (digs n (3 * Npos q + crN c)) d (fst (cnt n q c d)) /\ lfOK (lft n (3 * Npos q + crN c)) (snd (cnt n q c d)).
Proof.
  induction n as [|n IH]; intros q c d; [split; [unfold sdOK; cbn; lia|cbn [cnt snd lfOK lft]; destruct c; cbn [crN]; lia]|].
  assert (F : forall x c' d1, x < 4 -> (sdZ d1 = sdZ d + Z.of_N (wt x) - 3)%Z -> 3 * Npos q + crN c = 4 * crN c' + x ->
    sdOK (digs (S n) (3 * Npos q + crN c)) d (fst (crd n c' d1)) /\ lfOK (lft (S n) (3 * Npos q + crN c)) (snd (crd n c' d1))).
  { intros x c' d1 Hx Hd E. rewrite E, digs_S, lft_S by exact Hx. destruct (crd_ok n c' d1) as [A B]. split; [exact (sd_cons _ _ _ _ _ Hd A)|exact B]. }
  assert (G : forall x q' c' d1, x < 4 -> (sdZ d1 = sdZ d + Z.of_N (wt x) - 3)%Z -> 3 * Npos q + crN c = 4 * (3 * Npos q' + crN c') + x ->
    sdOK (digs (S n) (3 * Npos q + crN c)) d (fst (cnt n q' c' d1)) /\ lfOK (lft (S n) (3 * Npos q + crN c)) (snd (cnt n q' c' d1))).
  { intros x q' c' d1 Hx Hd E. rewrite E, digs_S, lft_S by exact Hx. destruct (IH q' c' d1) as [A B]. split; [exact (sd_cons _ _ _ _ _ Hd A)|exact B]. }
  clear IH. cbn [cnt].
  destruct q as [[q|q|]|[q|q|]|]; destruct c.
  1: apply (G 1). 4: apply (G 2). 7: apply (G 3).
  10: apply (G 3). 13: apply (G 0). 16: apply (G 1).
  19: apply (F 1). 22: apply (F 2). 25: apply (F 3).
  28: apply (G 2). 31: apply (G 3). 34: apply (G 0).
  37: apply (G 0). 40: apply (G 1). 43: apply (G 2).
  46: apply (F 2). 49: apply (F 3). 52: apply (F 0).
  55: apply (F 3). 58: apply (F 0). 61: apply (F 1).
  all: try reflexivity. all: try (cbn [crN]; lia). all: destruct d as [[|m]|[|m]]; cbn [sdZ wt]; clear;lia.
Qed.
Lemma zers_ok {A} (x : A) n : forall a, zers x n a = rev_append (repeat x n) a.
Proof. induction n as [|n IH]; intro a; [reflexivity|]. cbn [zers repeat rev_append]. apply IH. Qed.
Lemma brd_ok n c a : brd n c a = rev_append (map ltr (digs n (crN c))) a.
Proof.
  destruct n as [|n]; [reflexivity|]. assert (E : crN c = 4 * 0 + crN c) by lia. rewrite E, digs_S, digs0 by (destruct c; reflexivity).
  cbn [brd]. rewrite zers_ok. cbn [map rev_append]. replace (map ltr (repeat 0 n)) with (repeat pD n) by (induction n as [|n IH]; [reflexivity|cbn [repeat map]; rewrite <- IH; reflexivity]).
  destruct c; reflexivity.
Qed.
Lemma bld_ok n : forall q c a, bld n q c a = rev_append (map ltr (digs n (3 * Npos q + crN c))) a.
Proof.
  induction n as [|n IH]; intros q c a; [reflexivity|].
  assert (F : forall x c', x < 4 -> 3 * Npos q + crN c = 4 * crN c' + x ->
    brd n c' (ltr x :: a) = rev_append (map ltr (digs (S n) (3 * Npos q + crN c))) a).
  { intros x c' Hx E. rewrite E, digs_S by exact Hx. apply brd_ok. }
  assert (G : forall x q' c', x < 4 -> 3 * Npos q + crN c = 4 * (3 * Npos q' + crN c') + x ->
    bld n q' c' (ltr x :: a) = rev_append (map ltr (digs (S n) (3 * Npos q + crN c))) a).
  { intros x q' c' Hx E. rewrite E, digs_S by exact Hx. apply IH. }
  clear IH. cbn [bld].
  destruct q as [[q|q|]|[q|q|]|]; destruct c.
  1: apply (G 1). 3: apply (G 2). 5: apply (G 3).
  7: apply (G 3). 9: apply (G 0). 11: apply (G 1).
  13: apply (F 1). 15: apply (F 2). 17: apply (F 3).
  19: apply (G 2). 21: apply (G 3). 23: apply (G 0).
  25: apply (G 0). 27: apply (G 1). 29: apply (G 2).
  31: apply (F 2). 33: apply (F 3). 35: apply (F 0).
  37: apply (F 3). 39: apply (F 0). 41: apply (F 1).
  all: try reflexivity. all: cbn [crN]; lia.
Qed.
Lemma zerD_ok n : forall w z, zerD n (dg w ++ z) = dg (zers pD n w) ++ z.
Proof. induction n as [|n IH]; intros w z; [reflexivity|]. cbn [zerD zers]. exact (IH (pD :: w) z). Qed.
Lemma brdD_ok n c w z : brdD n c (dg w ++ z) = dg (brd n c w) ++ z.
Proof. destruct n as [|n]; [reflexivity|]. cbn [brdD brd]. destruct c; [exact (zerD_ok n (pD :: w) z)|exact (zerD_ok n (pC :: w) z)|exact (zerD_ok n (pB :: w) z)]. Qed.
Lemma bldD_ok n : forall q c w z, bldD n q c (dg w ++ z) = dg (bld n q c w) ++ z.
Proof.
  induction n as [|n IH]; intros q c w z; [reflexivity|]. cbn [bldD bld].
  pose proof (fun q c x => IH q c (x :: w) z) as G. pose proof (fun c x => brdD_ok n c (x :: w) z) as F. clear IH.
  destruct q as [[q|q|]|[q|q|]|]; destruct c; first [exact (G q _ pA)|exact (G q _ pB)|exact (G q _ pC)|exact (G q _ pD)|exact (F _ pA)|exact (F _ pB)|exact (F _ pC)|exact (F _ pD)].
Qed.

(* ---------- the lowest digits, until the value reaches the cap ---------- *)
Fixpoint lo (n : nat) (q : N) (c : cr) (w low : N) (acc : list (N * N)) : nat * N * cr * list (N * N) :=
  match n with
  | O => (O, q, c, acc)
  | S n' =>
    if (capC <=? low) && negb (q =? 0) then (n, q, c, acc) else
    let '(e, q') := dsplit q in let '(d, x) := dsplit (3 * e + crN c) in
    lo n' q' (match x with 0 => c0 | 1 => c1 | _ => c2 end) (N.min capC (4 * w)) (N.min capC (low + d * w)) ((d, low) :: acc)
  end.
Lemma lo_ok n : forall q c w low acc n1 q1 c' a1, low <= capC -> lo n q c w low acc = (n1, q1, c', a1) ->
  mk capC n (3 * q + crN c) w low acc = satl capC (digs n1 (3 * q1 + crN c')) a1 /\ lft n (3 * q + crN c) = lft n1 (3 * q1 + crN c') /\ (n1 + length a1 = n + length acc)%nat.
Proof.
  induction n as [|n IH]; intros q c w low acc n1 q1 c' a1 Hl H; cbn [lo] in H.
  - injection H as <- <- <- <-. repeat split.
  - destruct ((capC <=? low) && negb (q =? 0))%bool eqn:E0.
    + apply andb_true_iff in E0 as [H1 _]. apply N.leb_le in H1.
      injection H as <- <- <- <-. assert (low = capC) by lia. subst low. rewrite mk_satl. repeat split.
    + pose proof (dsplit_ok q) as E. destruct (dsplit q) as [e q']. destruct E as [E He].
      pose proof (dsplit_ok (3 * e + crN c)) as E2. destruct (dsplit (3 * e + crN c)) as [d x]. destruct E2 as [E2 Hd].
      assert (Hx : crN (match x with 0 => c0 | 1 => c1 | _ => c2 end) = x).
      { assert (Hc : crN c < 3) by (destruct c; reflexivity). assert (C : x = 0 \/ x = 1 \/ x = 2) by lia. destruct C as [-> |[-> | ->]]; reflexivity. }
      apply IH in H; [|lia]. rewrite Hx in H. destruct H as (A & B & C).
      assert (T : 3 * q + crN c = 4 * (3 * q' + x) + d) by lia. rewrite T. cbn [mk]. rewrite lft_S, (dsplit_uniq _ _ Hd) by exact Hd.
      split; [exact A|]. split; [exact B|]. cbn [length] in C. lia.
Qed.

(* ---------- the reading of an index: lowest letters, offset, digit left over ---------- *)
Inductive rdw := RD (n : nat) (q : positive) (c : cr) (base : list ps) (e : N) (u : option cr).
Definition sdN (n : N) (d : sdf) : N := match d with Pp m => n + ofn m | Mm m => n - ofn m end.
(* NP = 0 when P is outside the range of the fast path *)
Definition rngC (P : nat) (NP : N) : bool := if Nat.ltb K0 P then 4 * NP + 64 <=? capC else false.
Definition rd (P : nat) (NP rho : N) (c : cr) : option rdw :=
  if rngC P NP then
    let '(n, q, c', acc) := lo (S P) rho c 1 0 [] in
    match q with
    | Npos p =>
      let m := length acc in
      if Nat.leb 16 m then
        let '(d, u) := cnt n p c' (Pp 0) in
        let nn := NP + 1 - N.of_nat m in
        let e := sdN nn d in
        Some (RD n p c' (xwalk (m - 16) acc (2 * nn + e)) e u)
      else None
    | N0 =>
      (* All digits are already in acc when the carry is the only part left. *)
      match n with
      | O => Some (RD O xH c0 (xwalk (P - K0) acc 0) 0 (Some c'))
      | S _ => None
      end
    end
  else None.
Definition wdR (r : rdw) : list ps := match r with RD n q c b _ _ => bld n q c b end.
Definition dgR (r : rdw) (z : list nat) : list nat := match r with RD n q c b _ _ => bldD n q c (dg b ++ z) end.
Definition ceR (r : rdw) : N := match r with RD _ _ _ b e _ => e + cellsW b end.
Definition luR (r : rdw) : option cr := match r with RD _ _ _ _ _ u => u end.
Lemma dgR_ok r z : dgR r z = dg (wdR r) ++ z.
Proof. destruct r. apply bldD_ok. Qed.
Theorem rd_ok P rho c r : rd P (N.of_nat P) rho c = Some r ->
  (K0 < P)%nat /\ lfOK (lft (S P) (3 * rho + crN c)) (luR r) /\
  forall rho', 3 * rho' + 1 + 4 ^ N.of_nat (S P) * lft (S P) (3 * rho + crN c) = 3 * rho + crN c -> wdR r = blkN P rho' /\ ceR r = cellsW (blkN P rho').
Proof.
  unfold rd, rngC. destruct (Nat.ltb_spec K0 P) as [HP|]; [|discriminate]. destruct (N.leb_spec (4 * N.of_nat P + 64) capC) as [Hc|]; [|discriminate].
  destruct (lo (S P) rho c 1 0 []) as [[[n q] c'] acc] eqn:El.
  assert (H0c : 0 <= capC) by lia. destruct (lo_ok _ _ _ _ _ _ _ _ _ _ H0c El) as (A & B & C). cbn [length] in C.
  set (t := 3 * rho + crN c) in *.
  assert (X : forall rho', 3 * rho' + 1 + 4 ^ N.of_nat (S P) * lft (S P) t = t ->
    xwalk (P - K0) (mk capC (S P) t 1 0 []) 0 = blkN P rho').
  { intros rho' Hr.
    pose proof (mk_val capC (S P) t 1 0 []) as HV. cbn [length val] in HV. rewrite Nat.add_0_r in HV. change (4 ^ N.of_nat 0) with 1 in HV.
    destruct (mk_ok capC (S P) t 1 0 []) as (O1 & O2 & _); [exact I|cbn; lia|reflexivity|]. cbn [length] in O2. rewrite Nat.add_0_r in O2.
    pose proof (val_lt capC _ O1) as HL. rewrite O2 in HL.
    set (l := mk capC (S P) t 1 0 []) in *.
    assert (Hv : val l = 3 * rho' + 1) by lia.
    assert (EP : P = (P - K0 + K0)%nat) by lia.
    rewrite EP at 2. apply (xwalk_ok capC); [exact O1|rewrite O2; lia|rewrite Hv; lia| |lia|change (2 ^ 30) with capC; lia].
    rewrite <- EP. rewrite pow_L in HL. lia. }
  rewrite B in X. destruct q as [|p].
  - destruct n; [|discriminate]. intro H. injection H as <-. split; [exact HP|].
    rewrite B. split; [reflexivity|]. intros rho' Hr. specialize (X rho' Hr). rewrite A in X.
    cbn [digs satl map rev_append] in X. cbn [wdR ceR bld]. rewrite X. split; reflexivity.
  - cbv zeta. destruct (Nat.leb_spec 16 (length acc)) as [Hm|]; [|discriminate].
    destruct (cnt n p c' (Pp 0)) as [d u] eqn:Ec. intro H.
    apply (f_equal (fun o => match o with Some x => x | None => r end)) in H. cbv beta iota in H. subst r. cbv beta iota delta [luR wdR ceR].
    pose proof (cnt_ok n p c' (Pp 0)) as [S1 S2]. rewrite Ec in S1, S2. cbn [fst snd] in S1, S2. set (t1 := 3 * Npos p + crN c') in *.
    split; [exact HP|]. rewrite B. split; [exact S2|]. intros rho' Hr. specialize (X rho' Hr).
    assert (Lk : (P - K0 = length (digs n t1) + (length acc - 16))%nat) by (rewrite digs_len; unfold K0 in *; lia).
    pose proof (wts_le (digs n t1)) as WL. rewrite digs_len in WL.
    assert (E : sdN (N.of_nat P + 1 - N.of_nat (length acc)) d + 2 * N.of_nat n = wts (digs n t1)).
    { replace (N.of_nat P + 1 - N.of_nat (length acc)) with (N.of_nat n) by lia. unfold sdOK in S1. rewrite digs_len in S1. cbn [sdZ] in S1.
      destruct d as [m|m]; cbn [sdN sdZ] in *; rewrite ofn_eq; lia. }
    rewrite <- X, A, Lk. rewrite xw_satl by (first [apply digs_lt|rewrite digs_len; lia]).
    replace (2 * (N.of_nat P + 1 - N.of_nat (length acc)) + sdN (N.of_nat P + 1 - N.of_nat (length acc)) d) with (0 + wts (digs n t1)) by lia.
    split; [apply bld_ok|]. rewrite cellsW_rev. f_equal. pose proof (cells_wts (digs n t1)) as CW. rewrite digs_len in CW. lia.
Qed.
Lemma lft_rng n t : 4 ^ N.of_nat n * lft n t <= t /\ t < 4 ^ N.of_nat n * (lft n t + 1).
Proof.
  pose proof (mk_val capC n t 1 0 []) as H. destruct (mk_ok capC n t 1 0 []) as (O1 & O2 & _); [exact I|cbn; lia|reflexivity|].
  pose proof (val_lt capC _ O1) as HL. rewrite O2 in HL. cbn [length val] in H, HL. rewrite Nat.add_0_r in H, HL. change (4 ^ N.of_nat 0) with 1 in H.
  rewrite N.mul_add_distr_l. lia.
Qed.
(* the word of rho < LpN P *)
Lemma rd_E P rho r : rd P (ofn P) rho c1 = Some r -> luR r = Some c0 -> wdR r = blkN P rho /\ ceR r = cellsW (blkN P rho) /\ rho < LpN P.
Proof.
  intros H U. rewrite ofn_eq in H. destruct (rd_ok _ _ _ _ H) as (_ & L & W). rewrite U in L. cbn [lfOK crN] in L.
  cbn [crN] in W, L. destruct (W rho) as [W1 W2]; [rewrite L; lia|]. split; [exact W1|]. split; [exact W2|].
  pose proof (lft_rng (S P) (3 * rho + crN c1)) as R. cbn [crN] in R, W, L. rewrite L, pow_L in R. lia.
Qed.
