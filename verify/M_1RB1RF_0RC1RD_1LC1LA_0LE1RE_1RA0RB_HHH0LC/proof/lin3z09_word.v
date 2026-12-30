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

(* Save the low part until it covers every possible letter cost,
   or until there are no more digits. The low m digits have value v. *)
Fixpoint lower (budget : N) (n : nat) (q : N) (m : nat) (w v : N) :=
  match n with
  | O => (O,m,q,v)
  | S n' =>
    if budget <? v then (n,m,q,v) else
    let '(d,q') := dsplit q in
    lower budget n' q' (S m) (4*w) (v+d*w)
  end.
Lemma lower_ok b n : forall q m v, v < 4^N.of_nat m ->
  let '(n',m',q',v') := lower b n q m (4^N.of_nat m) v in
  (n'+m' = n+m)%nat /\ v' < 4^N.of_nat m' /\ (n' = O \/ b < v') /\
  v' + 4^N.of_nat m' * q' = v + 4^N.of_nat m * q.
Proof.
  induction n as [|n IH]; intros q m v H; cbn [lower].
  - auto.
  - destruct (N.ltb_spec b v); [auto|].
    pose proof (dsplit_ok q) as E. destruct (dsplit q) as [d q']. destruct E as [E Hd].
    rewrite <- pow4_S. specialize (IH q' (S m) (v+d*4^N.of_nat m) ltac:(rewrite pow4_S; nia)).
    destruct (lower _ _ _ _ _ _) as [[[n' m'] a] y].
    destruct IH as (A & B & C & D). split; [lia|]. split; [exact B|]. split; [exact C|].
    rewrite D, pow4_S, E. ring.
Qed.

(* The remaining digits are ordinary letters, with no borrow. *)
Fixpoint upper (n : nat) (q : N) (acc : list ps) :=
  match n with
  | O => (acc,q)
  | S n' => let '(d,q') := dsplit q in upper n' q' (pairOf d :: acc)
  end.
Lemma upper_ok n : forall q acc w, NF acc -> upper n q acc = (w,0) ->
  NF w /\ length w = (n + length acc)%nat /\
  Tv w = Tv acc + 4^N.of_nat (S (length acc))*q.
Proof.
  induction n as [|n IH]; intros q acc w HA H; cbn [upper] in H.
  - injection H as <- ->. split; [exact HA|]. split; [reflexivity|lia].
  - pose proof (dsplit_ok q) as E. destruct (dsplit q) as [d q']. destruct E as [E Hd].
    assert (A : nfz (pairOf d) = true /\ tdg (pairOf d) = d).
    { assert (d = 0 \/ d = 1 \/ d = 2 \/ d = 3) by lia.
      destruct H0 as [->|[->|[->| ->]]]; split; reflexivity. }
    destruct (IH _ _ _ ltac:(constructor; [exact (proj1 A)|exact HA]) H) as (HN & L & T).
    cbn [length Tv] in L, T. split; [exact HN|]. split; [lia|].
    rewrite T, (proj2 A), (pow4_S (S (length acc))), E. ring.
Qed.

(* Ignoring the final base-four digit gives the same window as lowW. *)
Lemma lowW_drop q d h : d < 4 ->
  lowW (4*q+d) (S h) = lowW q h ++ [pairOf (q mod 4)].
Proof.
  intro Hd. assert (E : (4*q+d)/4 = q) by (symmetry; apply (N.div_unique _ _ _ d); lia).
  induction h as [|h IH]; rewrite lowW_S, pow4_S, <- N.Div0.div_div, E.
  - change (4^N.of_nat 0) with 1. rewrite N.div_1_r. reflexivity.
  - rewrite IH, (lowW_S q h). reflexivity.
Qed.
(* Read h digits above the units place and retain the entire higher quotient. *)
Lemma upper_digits h : forall T acc, upper h (snd (dsplit T)) acc =
  (lowW T h ++ acc, T / 4 ^ N.of_nat (S h)).
Proof.
  induction h as [|h IH]; intros T acc;
    pose proof (dsplit_ok T) as E; destruct (dsplit T) as [d q]; destruct E as [-> Hd].
  - change (4 ^ N.of_nat 1) with 4. cbn [snd upper lowW app].
    f_equal. apply (N.div_unique _ _ _ d); lia.
  - cbn [snd upper]. pose proof (dsplit_ok q) as F. destruct (dsplit q) as [x r] eqn:D.
    destruct F as [F Hx]. assert (M : q mod 4 = x) by (symmetry; apply (N.mod_unique _ _ r); lia).
    specialize (IH q (pairOf x :: acc)). rewrite D in IH. cbn [snd] in IH.
    rewrite IH, lowW_drop, M, <- app_assoc, (pow4_S (S h)), <- N.Div0.div_div by assumption.
    replace ((4*q+d)/4) with q by (apply (N.div_unique _ _ _ d); lia). reflexivity.
Qed.
Definition digits T h := upper h (snd (dsplit T)) [].
Lemma digits_eq T h : digits T h = (lowW T h, T / 4 ^ N.of_nat (S h)).
Proof. unfold digits. rewrite upper_digits, app_nil_r. reflexivity. Qed.
Definition lowDigits T h := fst (digits T h).
Lemma lowDigits_eq T h : lowDigits T h = lowW T h.
Proof. unfold lowDigits. rewrite digits_eq. reflexivity. Qed.

Lemma scaled_bound w m v : v < 4^N.of_nat (S m) ->
  Tv w * 4^N.of_nat m + v < 4^N.of_nat (S (length w + m)).
Proof.
  intro H. rewrite pow4_S in H. change (S (length w + m)) with (S (length w) + m)%nat.
  rewrite Nat2N.inj_add, N.pow_add_r. pose proof (Tv_bnd w). nia.
Qed.
(* In 3*rho+1, the low value v pays the correction sD of the
   displayed prefix. Since every suffix keeps a positive balance,
   the leading digit always selects the ordinary letter. *)
Lemma high_block w m : forall v rho, NF w -> sD w < v -> v < 4^N.of_nat (S m) ->
  Tv w * 4^N.of_nat m + v = 3*rho+1 ->
  blkN (length w + m) rho = w ++ blkN m ((v-sD w-1)/3).
Proof.
  induction w as [|x w IH]; intros v rho HN H Hv E.
  - cbn [Tv sD length Nat.add app] in *.
    replace (v-0-1) with (rho*3) by lia. rewrite N.div_mul by lia. reflexivity.
  - apply Forall_cons_iff in HN as [Hx HN].
    pose proof (scaled_bound w m v Hv) as B. rewrite pow_L in B.
    cbn [sD] in H. cbn [Tv] in E. rewrite N.mul_add_distr_r, <- N.mul_assoc in E.
    rewrite <- N.pow_add_r, <- Nat2N.inj_add in E. cbn [Nat.add] in E. rewrite pow_L in E.
    set (L := LpN (length w + m)) in *.
    assert (R : blkN (length w + m) (rho - offp x L) = w ++ blkN m ((v-sD (x::w)-1)/3)).
    { cbn [sD]. rewrite N.sub_add_distr. apply IH; [exact HN|lia|lia|].
      pose proof (off3 x (length w + m)) as A. rewrite pow_L in A. fold L in A. lia. }
    cbn [length Nat.add app blkN]. fold L. rewrite <- R.
    destruct x; try discriminate; cbn [tdg offp dlt] in *; ncases; rewrite ?N.sub_add_distr; reflexivity.
Qed.

(* A long run of zero digits can leave the low index very close to
   either endpoint. Count from that endpoint until only twelve
   letters remain. The distance grows by at most one per letter. *)
Definition endIndex p (high : bool) d := if high then LpN p - d else d.
Fixpoint endWord k (high : bool) (d : N) :=
  match k with
  | O => blkFast 12 (endIndex 12 high d)
  | S j =>
    if high then pA :: endWord j true (d+1)
    else if d =? 0 then pDp :: endWord j true 1
    else pD :: endWord j false (d-1)
  end.
Lemma endWord_eq k : forall high d, d + N.of_nat k < LpN 12 ->
  endWord k high d = blkN (k+12) (endIndex (k+12) high d).
Proof.
  induction k as [|k IH]; intros high d H; [apply blkFast_eq|].
  assert (L : LpN 12 <= LpN (k+12)).
  { clear. induction k; [reflexivity|]. cbn [Nat.add]. rewrite (LpN_S (k+12)). lia. }
  destruct high; cbn [endIndex endWord Nat.add LpN blkN].
  - rewrite IH by lia. cbn [endIndex]. ncases. f_equal. f_equal. lia.
  - destruct (N.eqb_spec d 0); rewrite IH by lia; cbn [endIndex]; ncases; reflexivity.
Qed.
Definition atEnd p L r :=
  if Nat.leb 12 p then
    let k := (p-12)%nat in let n := ofn k in
    if r+n <? LpN 12 then endWord k false r
    else if (r <=? L) && (L-r+n <? LpN 12) then endWord k true (L-r)
    else blkFast p r
  else blkFast p r.
Lemma atEnd_eq p r : atEnd p (LpN p) r = blkN p r.
Proof.
  unfold atEnd. destruct (Nat.leb_spec 12 p); [|apply blkFast_eq]. cbv zeta.
  rewrite ofn_eq. destruct (N.ltb_spec (r + N.of_nat (p-12)) (LpN 12)).
  - rewrite endWord_eq by assumption. replace (p-12+12)%nat with p by lia. reflexivity.
  - destruct (N.leb_spec r (LpN p)); cbn [andb]; [|apply blkFast_eq].
    destruct (N.ltb_spec (LpN p-r+N.of_nat (p-12)) (LpN 12)); [|apply blkFast_eq].
    rewrite endWord_eq by assumption. replace (p-12+12)%nat with p by lia.
    unfold endIndex. f_equal. lia.
Qed.
Definition lowWord m r :=
  match m with
  | O => []
  | S p =>
    let L := lin3e0_fastphi.LpF p in
    if r =? 0 then pDp :: atEnd p L (L-1)
    else if r <=? L then pD :: atEnd p L (r-1)
    else if r <=? 2*L then pC :: atEnd p L (r-L-1)
    else if r =? 2*L+1 then pBp :: atEnd p L (L-1)
    else if r <=? 3*L+1 then pB :: atEnd p L (r-2*L-2)
    else pA :: atEnd p L (r-3*L-2)
  end.
Lemma lowWord_eq m r : lowWord m r = blkN m r.
Proof.
  destruct m; [reflexivity|]. cbn [lowWord].
  rewrite lin3e0_fastphi.LpF_eq, !atEnd_eq. reflexivity.
Qed.

(* At most four units per letter cover sD w. The consumer can
   use the cell count or concatenate the two words. An index beyond
   this register's range goes through the unmodified decoder. *)
Definition readWord {A : Type} (use : list ps -> list ps -> N -> A) P rho :=
  let NP := ofn P in
  let '(n,m,q,v) := lower (4*NP) (S P) (3*rho+1) 0 1 0 in
  match m, upper n q [] with
  | S k, (w,0) =>
      let e := cellsW w in
      let D := e + 2*(NP-ofn k) in
      use w (lowWord k ((v-D-1)/3)) e
  | _, _ => use [] (blkFast P rho) 0
  end.
Theorem readWord_ok {A : Type} (use : list ps -> list ps -> N -> A) (K : list ps -> A) P rho :
  (forall w b, use w b (cellsW w) = K (w++b)) ->
  readWord use P rho = K (blkN P rho).
Proof.
  intro F. assert (B : use [] (blkFast P rho) 0 = K (blkN P rho)).
  { rewrite <- blkFast_eq. apply (F []). }
  unfold readWord. cbv zeta. rewrite ofn_eq.
  pose proof (lower_ok (4*N.of_nat P) (S P) (3*rho+1) 0 0 ltac:(reflexivity)) as L.
  change (4^N.of_nat 0) with 1 in L.
  destruct (lower _ _ _ _ _ _) as [[[n [|k]] q] v]; [exact B|].
  destruct L as (Len & Hv & Hc & T). destruct (upper n q []) as [w [|p]] eqn:E; [|exact B].
  destruct (upper_ok _ _ _ _ (Forall_nil _) E) as (HN & Hw & Ew).
  cbn [length Tv] in Hw, Ew. change (4^N.of_nat 1) with 4 in Ew.
  assert (HP : (length w + k = P)%nat) by lia.
  assert (V : Tv w * 4^N.of_nat k + v = 3*rho+1) by (rewrite pow4_S in T; nia).
  assert (D : sD w < v).
  { destruct Hc as [H|H].
    - destruct w; [cbn [Tv sD] in *; lia|cbn [length] in Hw; lia].
    - assert (sD w <= 4*N.of_nat (length w)).
      { clear -HN. induction HN as [|x w _ IH]; [reflexivity|].
        cbn [length sD]. destruct x; cbn [dlt]; lia. }
      lia. }
  pose proof (high_block w k v rho HN D Hv V) as W. rewrite HP in W.
  rewrite W, lowWord_eq, ofn_eq. replace (N.of_nat P-N.of_nat k) with (N.of_nat (length w)) by lia.
  rewrite cellsW_nf by exact HN. apply F.
Qed.
