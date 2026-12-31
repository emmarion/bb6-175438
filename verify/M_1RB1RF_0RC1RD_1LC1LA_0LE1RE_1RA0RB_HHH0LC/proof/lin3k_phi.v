From L3 Require Import r_to_t_count.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_round.
Import lin3r_round lin3t_round.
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
Lemma tl0_dt k X : tl0 (dt (S k) ++ X) = dt k ++ X.
Proof. destruct k; reflexivity. Qed.
Lemma nz_dt k X : nz (dt (S k) ++ X) = true.
Proof. destruct k; reflexivity. Qed.
Lemma walk_stk D : forall W, D <> [] -> nz W = true -> walk (stk D) W = Some (enc (inc_head D) ++ tl0 W).
Proof.
  induction D as [|v D IH] using rev_ind; intros W HD HW; [congruence|].
  unfold stk. rewrite map_app, rev_app_distr. cbn [map rev app walk].
  replace (2 <=? v + 2) with true by (symmetry; apply Nat.leb_le; lia). rewrite HW. cbn [andb].
  unfold wstep. replace (v + 2 - 2) with v by lia.
  destruct D as [|d D].
  - cbn. rewrite app_nil_r, <- app_assoc. reflexivity.
  - replace (repeat Tp v ++ T1 :: tl0 W) with (dt (S v) ++ tl0 W) by (cbn [dt]; rewrite <- app_assoc; reflexivity).
    rewrite IH by (try discriminate; apply nz_dt). rewrite tl0_dt.
    replace (inc_head ((d :: D) ++ [v])) with (inc_head (d :: D) ++ [v]) by reflexivity.
    rewrite enc_app. cbn [enc]. rewrite app_nil_r, <- !app_assoc. reflexivity.
Qed.
Lemma sw01 H : forall D R, Forall (fun x => x <= 1) H ->
  sweepE (stk D) (enc H ++ R) = sweepE (stk (D ++ H)) R.
Proof.
  induction H as [|h H IH]; intros D R HF; [rewrite app_nil_r; reflexivity|].
  inversion HF as [|? ? Hh HF']; subst.
  replace (D ++ h :: H) with ((D ++ [h]) ++ H) by (rewrite <- app_assoc; reflexivity).
  rewrite <- IH by exact HF'.
  unfold stk at 2. rewrite map_app, rev_app_distr. cbn [map rev app].
  destruct h as [|[|h]]; [| |lia]; cbn [enc dt repeat app sweepE]; reflexivity.
Qed.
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
Lemma addLast_ne c D : D <> [] -> addLast c D <> [].
Proof.
  intro HD. destruct D as [|d D] using rev_ind; [congruence|].
  rewrite addLast_snoc. intro Hn. apply app_eq_nil in Hn. destruct Hn; discriminate.
Qed.
Lemma inc_head_app X Y : X <> [] -> inc_head (X ++ Y) = inc_head X ++ Y.
Proof. destruct X; [congruence | reflexivity]. Qed.
Lemma app_ne {A} (X Y : list A) : X <> [] -> X ++ Y <> [].
Proof. intros H Hn. apply app_eq_nil in Hn. destruct Hn. contradiction. Qed.
Lemma rest_ext K W K' W' T : sweepE K W = sweepE K' W' -> rest K W T = rest K' W' T.
Proof. intro H. unfold rest. rewrite H. reflexivity. Qed.
Lemma roundT_head H Y T : Forall (fun x => x <= 1) H ->
  roundT (enc (2 :: H ++ Y)) T = rest (stk (1 :: H)) (enc Y) T.
Proof.
  intro HH. change (enc (2 :: H ++ Y)) with (Tp :: T1 :: enc (H ++ Y)).
  apply rest_ext. rewrite enc_app. change [3] with (stk [1]). rewrite sw01 by exact HH. reflexivity.
Qed.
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
(* B' turns the scan. Each other pair passes its carry to the left
   and leaves a low digit that can absorb a carry from the right. *)
Lemma push_pair x D R : x <> pBp -> D <> [] ->
  sweepE (stk D) (enc (pdig x) ++ R) =
  sweepE (stk (addLast (cy x) D ++ pdig (pre x))) R.
Proof.
  intros Hx HD. destruct x; try congruence; cbn [pdig cy pre]; try apply sw01; try repeat constructor.
  destruct (exists_last HD) as [V [d ->]]. rewrite addLast_snoc.
  change ([1;0]) with ([1] ++ [0]). rewrite app_assoc, !stk_snoc. reflexivity.
Qed.
Lemma inc_pair c x D : x <> pBp ->
  addLast c (D ++ pdig (pre x)) = D ++ pdig (if c then pinc (pre x) else pre x).
Proof.
  intro Hx. rewrite addLast_app by (destruct x; discriminate).
  destruct c, x; try congruence; reflexivity.
Qed.
Lemma sw_pairs w : forall D R, D <> [] -> ~ In pBp w ->
  sweepE (stk D) (enc (dg w) ++ R) =
  let '(w1, c1, _) := rndc false w in sweepE (stk (addLast c1 D ++ dg w1)) R.
Proof.
  induction w as [|x w IH]; intros D R HD Hb.
  - cbn. rewrite app_nil_r. reflexivity.
  - assert (Hx : x <> pBp) by (intro; apply Hb; left; congruence).
    cbn [dg]. rewrite enc_app, <- app_assoc, push_pair, rndc_cons by assumption.
    rewrite IH by (apply app_ne, addLast_ne, HD || (intro; apply Hb; right; assumption)).
    destruct (rndc false w) as [[w' c] e]. rewrite inc_pair by assumption.
    cbn [dg]. rewrite <- app_assoc. reflexivity.
Qed.
Lemma rndc_carry w : ~ In pBp w ->
  let '(w1, c1, e1) := rndc false w in let '(w2, c2, e2) := rndc true w in
  e2 = true /\ forall X, addLast true (addLast c1 X ++ dg w1) = addLast c2 X ++ dg w2.
Proof.
  induction w as [|x w IH]; intro Hb.
  - cbn [rndc dg]. split; [reflexivity|]. intro X. rewrite !app_nil_r. reflexivity.
  - assert (Hx : x <> pBp) by (intro; apply Hb; left; congruence).
    specialize (IH ltac:(intro; apply Hb; right; assumption)).
    rewrite !rndc_cons by exact Hx.
    destruct (rndc false w) as [[w1 c1] e1], (rndc true w) as [[w2 c2] e2].
    split; [apply IH|]. intro X. cbn [dg]. rewrite !app_assoc, <- !inc_pair by assumption. apply IH.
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
(* The terminal fragment is specified only on a stack. Any B' in the
   prefix turns the head before the fragment, leaving it untouched. *)
Lemma rest_prefix w R T cin Z U cells :
  (~ In pBp w -> forall X, X <> [] ->
     rest (stk X) R T = Some (enc (inc_head (addLast cin X)) ++ Z, U, cells)) ->
  forall D, D <> [] -> rest (stk D) (enc (dg w) ++ R) T =
    let '(w', c, e) := rndc cin w in
    Some (enc (inc_head (addLast c D ++ dg w')) ++ (if e then Z else R),
          if e then U else T, if e then cells else 0).
Proof.
  induction w as [|x w IH]; intros H D HD.
  - cbn [dg enc app rndc]. rewrite app_nil_r. apply H; auto.
  - cbn [dg]. rewrite enc_app, <- app_assoc. destruct (ps_eq_dec x pBp) as [->|Hx].
    + cbn [pdig enc dt repeat app rndc rest sweepE Nat.leb Nat.sub].
      rewrite walk_stk by (assumption || reflexivity).
      rewrite inc_head_app by exact HD. rewrite enc_app, <- app_assoc. cbn [dg pdig enc dt tl0 app]. reflexivity.
    + rewrite (rest_ext _ _ _ _ _ (push_pair x D _ Hx HD)), rndc_cons by exact Hx.
      rewrite IH by (apply app_ne, addLast_ne, HD ||
        (intros Hb; apply H; intros [E|E]; congruence)).
      destruct (rndc cin w) as [[w' c] e]. rewrite inc_pair by exact Hx.
      cbn [dg]. rewrite <- app_assoc. reflexivity.
Qed.
Theorem rest_dig D w T : D <> [] -> T = tE \/ T = t1 ->
  rest (stk D) (enc (dg w ++ [0])) T =
  let '(w', c, e) := rnd w in Some (enc (inc_head (addLast c D ++ dg w' ++ [0])), T, if e then 4 else 0).
Proof.
  intros HD HT. rewrite enc_app. unfold rnd.
  rewrite (rest_prefix w _ T true (enc [0]) T 4); [| |exact HD].
  - destruct (rndc true w) as [[w' c] e]. rewrite (app_assoc _ _ [0]), (inc_head_app _ [0]) by (apply app_ne, addLast_ne, HD).
    rewrite (enc_app _ [0]). destruct e; reflexivity.
  - intros _ X HX. destruct (exists_last HX) as [V [d ->]]. rewrite addLast_snoc, stk_snoc.
    assert (HW := walk_stk (V ++ [S d]) [T1] ltac:(intro E; apply app_eq_nil in E; destruct E; discriminate) eq_refl).
    rewrite stk_snoc in HW. cbn [Nat.add] in HW. destruct HT as [->| ->]; cbn [enc dt app rest sweepE endT Nat.leb Nat.eqb]; rewrite HW; reflexivity.
Qed.
Theorem dsweep_dig H w T : H <> [] -> Forall (fun x => x <= 1) H -> T = tE \/ T = t1 ->
  dsweep (enc (H ++ dg w ++ [0])) T =
  let '(w', c, e) := rnd w in Some (enc (inc_head (addLast c H) ++ dg w' ++ [0]), T, if e then 4 else 0).
Proof.
  intros HH0 HH HT. unfold dsweep, rest. rewrite !enc_app.
  change (sweepE [] (enc H ++ enc (dg w) ++ enc [0])) with (sweepE (stk []) (enc H ++ enc (dg w) ++ enc [0])).
  rewrite sw01 by exact HH. cbn [app]. rewrite <- enc_app.
  fold (rest (stk H) (enc (dg w ++ [0])) T).
  rewrite rest_dig by assumption.
  destruct (rnd w) as [[w' c] e].
  rewrite inc_head_app by (apply addLast_ne; exact HH0). reflexivity.
Qed.
Lemma round_sweep X T : roundT (enc (2 :: X)) T = dsweep (enc (1 :: X)) T.
Proof. reflexivity. Qed.
Theorem bridge H w T : Forall (fun x => x <= 1) H -> T = tE \/ T = t1 ->
  roundT (enc (2 :: H ++ dg w ++ [0])) T =
  let '(w', c, e) := rnd w in Some (enc (addLast c (2 :: H) ++ dg w' ++ [0]), T, if e then 4 else 0).
Proof.
  intros HH HT. rewrite round_sweep. change (1 :: H ++ dg w ++ [0]) with ((1 :: H) ++ dg w ++ [0]).
  rewrite dsweep_dig by (discriminate || exact HT || (constructor; [lia|exact HH])).
  destruct (rnd w) as [[w' c] e]. pose proof (inc_head_addLast c 1 H []) as E. rewrite !app_nil_r in E. rewrite E. reflexivity.
Qed.
Fixpoint Lp (p : nat) : nat := match p with O => 1 | S p' => 4 * Lp p' + 1 end.
Fixpoint blk (p rho : nat) : list ps :=
  match p with
  | O => []
  | S p' =>
      let l := Lp p' in
      if rho =? 0 then pDp :: blk p' (l - 1)
      else if rho <=? l then pD :: blk p' (rho - 1)
      else if rho <=? 2 * l then pC :: blk p' (rho - l - 1)
      else if rho =? 2 * l + 1 then pBp :: blk p' (l - 1)
      else if rho <=? 3 * l + 1 then pB :: blk p' (rho - 2 * l - 2)
      else pA :: blk p' (rho - 3 * l - 2)
  end.
Lemma Lp_pos p : 1 <= Lp p.
Proof. induction p; cbn; lia. Qed.
Ltac blk_cases := cbn [blk];
  repeat match goal with
  | |- context [?a =? ?b] => destruct (Nat.eqb_spec a b); [try lia|try lia]
  | |- context [?a <=? ?b] => destruct (Nat.leb_spec a b); [try lia|try lia]
  end; try reflexivity.
Lemma blkS_0 p : blk (S p) 0 = pDp :: blk p (Lp p - 1).
Proof. reflexivity. Qed.
Lemma blkS_D p r : 1 <= r <= Lp p -> blk (S p) r = pD :: blk p (r - 1).
Proof. intro. blk_cases. Qed.
Lemma blkS_C p r : Lp p + 1 <= r <= 2 * Lp p -> blk (S p) r = pC :: blk p (r - Lp p - 1).
Proof. intro. blk_cases. Qed.
Lemma blkS_b p r : r = 2 * Lp p + 1 -> blk (S p) r = pBp :: blk p (Lp p - 1).
Proof. intro. blk_cases. Qed.
Lemma blkS_B p r : 2 * Lp p + 2 <= r <= 3 * Lp p + 1 -> blk (S p) r = pB :: blk p (r - 2 * Lp p - 2).
Proof. intro. blk_cases. Qed.
Lemma blkS_A p r : 3 * Lp p + 2 <= r -> blk (S p) r = pA :: blk p (r - 3 * Lp p - 2).
Proof. intro. blk_cases. Qed.
Lemma rnd_cons x w : x <> pBp ->
  rnd (x :: w) = ((if snd (fst (rnd w)) then pinc (pre x) else pre x) :: fst (fst (rnd w)), cy x, snd (rnd w)).
Proof. intro Hx. unfold rnd. rewrite rndc_cons by exact Hx. destruct (rndc true w) as [[? ?] ?]; reflexivity. Qed.
Definition predw (p rho : nat) := if rho =? 0 then Lp p - 1 else rho - 1.
Ltac fin := match goal with |- (?x :: blk ?q ?a, ?c, ?e) = (?x :: blk ?q ?b, ?c, ?e) =>
  replace a with b by (repeat match goal with x := _ |- _ => unfold x in *; clear x end; lia); reflexivity end.
Theorem rnd_blk p : forall rho, rho < Lp p ->
  exists e, rnd (blk p rho) = (blk p (predw p rho), rho =? 0, e).
Proof.
  induction p as [|p IH]; intros rho Hr.
  - cbn in Hr. assert (rho = 0) by lia. subst. exists true. reflexivity.
  - pose proof (Lp_pos p) as Hl. cbn [Lp] in Hr. unfold predw. cbn [Lp].
    set (l := Lp p) in *.
    assert (IH' : forall r, r < l -> fst (fst (rnd (blk p r))) = blk p (predw p r) /\ snd (fst (rnd (blk p r))) = (r =? 0)).
    { intros r H0. destruct (IH r H0) as [e He]. rewrite He. split; reflexivity. }
    destruct (Nat.eqb_spec rho 0) as [->|H0].
    +
      rewrite blkS_0, rnd_cons by discriminate. fold l.
      destruct (IH' (l - 1) ltac:(unfold l in *; lia)) as [E1 E2]. rewrite E1, E2. unfold predw.
      exists (snd (rnd (blk p (l - 1)))). cbn [cy pre].
      destruct (Nat.eqb_spec (l - 1) 0) as [Hz|Hz]; cbn [pinc].
      * rewrite (blkS_B p) by (unfold l in *; lia). fin.
      * rewrite (blkS_A p) by (unfold l in *; lia). fin.
    + destruct (Nat.leb_spec rho l).
      *
        rewrite (blkS_D p) by (unfold l in *; lia). rewrite rnd_cons by discriminate.
        destruct (IH' (rho - 1) ltac:(unfold l in *; lia)) as [E1 E2]. rewrite E1, E2. unfold predw.
        exists (snd (rnd (blk p (rho - 1)))). cbn [cy pre].
        destruct (Nat.eqb_spec (rho - 1) 0) as [Hz|Hz]; cbn [pinc].
        -- replace (rho - 1) with 0 by lia. rewrite blkS_0. reflexivity.
        -- rewrite (blkS_D p (rho - 1)) by (unfold l in *; lia). reflexivity.
      * destruct (Nat.leb_spec rho (2 * l)).
        --
          rewrite (blkS_C p) by (unfold l in *; lia). rewrite rnd_cons by discriminate. fold l.
          destruct (IH' (rho - l - 1) ltac:(unfold l in *; lia)) as [E1 E2]. rewrite E1, E2. unfold predw.
          exists (snd (rnd (blk p (rho - l - 1)))). cbn [cy pre].
          destruct (Nat.eqb_spec (rho - l - 1) 0) as [Hz|Hz]; cbn [pinc].
          ++ rewrite (blkS_D p (rho - 1)) by (unfold l in *; lia). fin.
          ++ rewrite (blkS_C p (rho - 1)) by (unfold l in *; lia). fold l. fin.
        -- destruct (Nat.eqb_spec rho (2 * l + 1)).
          ++
            rewrite (blkS_b p) by (unfold l in *; lia). fold l. exists false. unfold rnd. cbn [rndc].
            rewrite (blkS_C p (rho - 1)) by (unfold l in *; lia). fold l. fin.
          ++ destruct (Nat.leb_spec rho (3 * l + 1)).
            **
              rewrite (blkS_B p) by (unfold l in *; lia). rewrite rnd_cons by discriminate. fold l.
              destruct (IH' (rho - 2 * l - 2) ltac:(unfold l in *; lia)) as [E1 E2]. rewrite E1, E2. unfold predw.
              exists (snd (rnd (blk p (rho - 2 * l - 2)))). cbn [cy pre].
              destruct (Nat.eqb_spec (rho - 2 * l - 2) 0) as [Hz|Hz]; cbn [pinc].
              --- rewrite (blkS_b p (rho - 1)) by (unfold l in *; lia). reflexivity.
              --- rewrite (blkS_B p (rho - 1)) by (unfold l in *; lia). fold l. fin.
            **
              rewrite (blkS_A p) by (unfold l in *; lia). rewrite rnd_cons by discriminate. fold l.
              destruct (IH' (rho - 3 * l - 2) ltac:(unfold l in *; lia)) as [E1 E2]. rewrite E1, E2. unfold predw.
              exists (snd (rnd (blk p (rho - 3 * l - 2)))). cbn [cy pre].
              destruct (Nat.eqb_spec (rho - 3 * l - 2) 0) as [Hz|Hz]; cbn [pinc].
              --- rewrite (blkS_B p (rho - 1)) by (unfold l in *; lia). fold l. fin.
              --- rewrite (blkS_A p (rho - 1)) by (unfold l in *; lia). fold l. fin.
Qed.
Definition phiE (P rho : nat) : list nat := 2 :: dg (blk P rho) ++ [0].
Definition phiO (P s : nat) : list nat :=
  if s =? 0 then 2 :: 2 :: dg (blk P (Lp P - 1)) ++ [0]
  else if s <=? Lp P then 2 :: 1 :: dg (blk P (s - 1)) ++ [0]
  else 2 :: 0 :: dg (blk P (s - Lp P - 1)) ++ [0].
Definition phiVO_hw (P s : nat) : list nat * list ps :=
  if s =? 0 then ([2], blk P (Lp P - 1))
  else if s <=? Lp P then ([1], blk P (s - 1)) else ([0], blk P (s - Lp P - 1)).
Lemma phiO_hw P s : phiO P s = 2 :: fst (phiVO_hw P s) ++ dg (snd (phiVO_hw P s)) ++ [0].
Proof. unfold phiO, phiVO_hw. destruct (s =? 0); [|destruct (s <=? Lp P)]; reflexivity. Qed.
(* Both encodings have the same odd indices. Crossing a block boundary
   increments the one-digit head and wraps its residue to Lp P - 1. *)
Definition sof P h rho := if h =? 0 then rho + Lp P + 1 else rho + 1.
Lemma odd_codes P h rho : h <= 1 -> rho < Lp P ->
  phiVO_hw P (sof P h rho) = ([h], blk P rho).
Proof.
  intros Hh Hr. unfold phiVO_hw, sof. destruct h as [|[|h]]; [| |lia]; cbn [Nat.eqb];
    rewrite (proj2 (Nat.eqb_neq _ 0)) by lia.
  - rewrite (proj2 (Nat.leb_gt _ _)) by lia. f_equal. f_equal. lia.
  - rewrite (proj2 (Nat.leb_le _ _)) by lia. f_equal. f_equal. lia.
Qed.
Lemma odd_step P s : 1 <= s <= 2 * Lp P ->
  exists h r, h <= 1 /\ r < Lp P /\
    phiVO_hw P s = ([h], blk P r) /\
    phiVO_hw P (s - 1) = ([if r =? 0 then S h else h], blk P (predw P r)).
Proof.
  intro Hs. assert (A : exists h r, h <= 1 /\ r < Lp P /\ s = sof P h r).
  { destruct (le_dec s (Lp P)).
    - exists 1, (s - 1). unfold sof. cbn [Nat.eqb]. lia.
    - exists 0, (s - Lp P - 1). unfold sof. cbn [Nat.eqb]. lia. }
  destruct A as (h & r & Hh & Hr & ->). exists h, r. rewrite odd_codes by lia.
  split; [assumption|]. split; [assumption|]. split; [reflexivity|]. unfold predw.
  destruct (Nat.eqb_spec r 0) as [->|R].
  - destruct h as [|[|h]]; [|reflexivity|lia].
    replace (sof P 0 0 - 1) with (sof P 1 (Lp P - 1)) by (unfold sof; cbn [Nat.eqb]; lia).
    apply odd_codes; lia.
  - replace (sof P h r - 1) with (sof P h (r - 1)) by (unfold sof; destruct (h =? 0); lia).
    apply odd_codes; lia.
Qed.
Theorem shedO P T : roundT (enc (phiO P 0)) T = Some (enc (1 :: 0 :: dg (blk P (Lp P - 1)) ++ [0]), T, 0).
Proof. reflexivity. Qed.
Lemma Lp_Z p : (3 * Z.of_nat (Lp p) = 4 ^ Z.of_nat (S p) - 1)%Z.
Proof.
  induction p as [|p IH]; [reflexivity|].
  cbn [Lp]. rewrite Nat2Z.inj_add, Nat2Z.inj_mul. rewrite (Nat2Z.inj_succ (S p)), Z.pow_succ_r by lia. lia.
Qed.
Definition phi_ (x : ps) : nat := match x with pA | pB | pBp => 1 | _ => 0 end.
Definition plo (x : ps) : nat := match x with pA | pC => 0 | pB | pD => 1 | _ => 2 end.
Definition tailOf (lo : nat) : tailT := match lo with O => t11 | 1 => t011 | _ => t0011 end.
Definition vbody (H : list nat) (w : list ps) : list nat := 2 :: H ++ dg (removelast w) ++ [phi_ (last w pA)].
Definition vtail (w : list ps) : tailT := tailOf (plo (last w pA)).
Lemma pdig_hl x : pdig x = [phi_ x; plo x].
Proof. destruct x; reflexivity. Qed.
Lemma removelast_snoc {A} (u : list A) x : removelast (u ++ [x]) = u.
Proof. apply removelast_last. Qed.
Lemma last_snoc {A} (u : list A) x d : last (u ++ [x]) d = x.
Proof. apply last_last. Qed.
(* In the V register the low digit of the final pair lives in the
   tail. It performs exactly one pair step, including its read cost. *)
Definition last_step x := match x with pBp => pC | _ => pinc (pre x) end.
Definition last_read x := match x with pBp => false | _ => true end.
Lemma last_round x : rndc true [x] = ([last_step x], cy x, last_read x).
Proof. destruct x; reflexivity. Qed.
Lemma rest_last x D : D <> [] ->
  rest (stk D) (enc [phi_ x]) (tailOf (plo x)) =
    Some (enc (inc_head (addLast (cy x) D)) ++ enc [phi_ (last_step x)],
          tailOf (plo (last_step x)), if last_read x then 4 else 0).
Proof.
  intros HD. destruct (exists_last HD) as [V [d ->]].
  assert (HW : forall b h, walk ((h + 2) :: (b + 2) :: stk V) [Tp] =
      Some (enc (inc_head (V ++ [b])) ++ enc [h])).
  { intros b h. rewrite <- !stk_snoc, walk_stk by
      (reflexivity || (intro E; apply app_eq_nil in E; destruct E; discriminate)).
    rewrite inc_head_app by (intro E; apply app_eq_nil in E; destruct E; discriminate).
    rewrite enc_app. cbn [tl0]. rewrite app_nil_r. reflexivity. }
  pose proof (walk_stk (V ++ [d]) [T1] HD eq_refl) as HB. rewrite stk_snoc in HB.
  pose proof (HW d 1) as H1. pose proof (HW d 0) as H0. pose proof (HW (S d) 1) as HP.
  cbn [Nat.add] in H1, H0, HP. rewrite addLast_snoc, stk_snoc.
  destruct x; cbn [phi_ plo tailOf enc dt repeat app rest sweepE endT Nat.leb Nat.sub Nat.eqb];
    rewrite ?HB, ?H0, ?H1, ?HP; reflexivity.
Qed.
Theorem bridgeV H w x : Forall (fun y => y <= 1) H ->
  roundT (enc (vbody H (w ++ [x]))) (vtail (w ++ [x])) =
  let '(w', c, e) := rnd (w ++ [x]) in
  Some (enc (addLast c (2 :: H) ++ dg (removelast w') ++ [phi_ (last w' pA)]), vtail w', if e then 4 else 0).
Proof.
  intro HH. unfold vbody, vtail, rnd. rewrite removelast_snoc, last_snoc, roundT_head by exact HH.
  rewrite enc_app, rndc_cat, last_round.
  rewrite (rest_prefix w _ _ (cy x) _ _ _ (fun _ => rest_last x)) by discriminate.
  destruct (rndc (cy x) w) as [[w' c] e]. rewrite inc_head_addLast.
  destruct e; rewrite removelast_snoc, last_snoc, <- enc_app, <- app_assoc; reflexivity.
Qed.
Lemma blk_len p : forall rho, length (blk p rho) = p.
Proof.
  induction p as [|p IH]; intro rho; [reflexivity|]. cbn [blk].
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; cbn [length]; rewrite IH; reflexivity.
Qed.
Lemma blk_split p rho : 1 <= p -> exists w x, blk p rho = w ++ [x].
Proof.
  intro Hp. assert (Hn : blk p rho <> []) by (intro Hn; apply (f_equal (@length ps)) in Hn; rewrite blk_len in Hn; cbn in Hn; lia).
  destruct (exists_last Hn) as [w [x Hx]]. exists w, x. exact Hx.
Qed.
Definition phiVE (P rho : nat) : list nat * tailT := (vbody [] (blk P rho), vtail (blk P rho)).
Definition phiVO (P s : nat) : list nat * tailT :=
  (vbody (fst (phiVO_hw P s)) (snd (phiVO_hw P s)), vtail (snd (phiVO_hw P s))).
(* A register is a digit head, a word and an ending: a last digit 0
   before the tail T, or the low digit of the last pair in the tail. *)
Definition regD (en : option tailT) (D : list nat) (w : list ps) : list nat * tailT :=
  match en with
  | Some T => (D ++ dg w ++ [0], T)
  | None => (D ++ dg (removelast w) ++ [phi_ (last w pA)], vtail w)
  end.
Definition endingOK (en : option tailT) (P : nat) : Prop :=
  match en with Some T => T = tE \/ T = t1 | None => 1 <= P end.
Definition roundR (R R' : list nat * tailT) (c : nat) : Prop :=
  roundT (enc (fst R)) (snd R) = Some (enc (fst R'), snd R', c).
Theorem bridgeR en H w : Forall (fun x => x <= 1) H -> endingOK en (length w) ->
  let '(w', c, e) := rnd w in roundR (regD en (2 :: H) w) (regD en (addLast c (2 :: H)) w') (if e then 4 else 0).
Proof.
  intros HH HE. unfold roundR. destruct en as [T|]; cbn [regD fst snd endingOK] in *.
  - pose proof (bridge H w T HH HE) as B. destruct (rnd w) as [[w' c] e]. exact B.
  - destruct (exists_last (l := w) ltac:(destruct w; [cbn in HE; lia|discriminate])) as (u & x & ->).
    pose proof (bridgeV H u x HH) as B. destruct (rnd (u ++ [x])) as [[w' c] e]. exact B.
Qed.
Definition regHw (o : bool) (P s : nat) : list nat * list ps := if o then phiVO_hw P s else ([], blk P s).
Definition regF (o : bool) (P : nat) (en : option tailT) (s : nat) : list nat * tailT :=
  regD en (2 :: fst (regHw o P s)) (snd (regHw o P s)).
Theorem reg_step (o : bool) P en s : endingOK en P -> 1 <= s <= (if o then 2 * Lp P else Lp P - 1) ->
  exists c, roundR (regF o P en s) (regF o P en (s - 1)) c.
Proof.
  intros HE Hs. unfold regF.
  assert (A : exists H r, Forall (fun x => x <= 1) H /\ r < Lp P /\ regHw o P s = (H, blk P r) /\
    2 :: fst (regHw o P (s - 1)) = addLast (r =? 0) (2 :: H) /\ snd (regHw o P (s - 1)) = blk P (predw P r)).
  { destruct o; cbn [regHw].
    - destruct (odd_step P s Hs) as (d & r & Hd & Hr & A & B). exists [d], r. rewrite A, B.
      repeat split; [constructor; [exact Hd|constructor]|exact Hr|destruct (r =? 0); reflexivity].
    - exists (@nil nat), s. unfold predw. replace (s =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
      repeat split; [constructor|lia]. }
  destruct A as (H & r & HH & Hr & A & B & C). rewrite A, B, C. destruct (rnd_blk P r Hr) as [e R].
  pose proof (bridgeR en H (blk P r) HH ltac:(rewrite blk_len; exact HE)) as D. rewrite R in D. eexists. exact D.
Qed.
Theorem reg_end o P en : endingOK en P ->
  exists c, roundR (regF o P en 0) (regD en (if o then [1; 0] else [3]) (blk P (Lp P - 1))) c.
Proof.
  intro HE. destruct o; [exists 0; destruct en; reflexivity|]. destruct (rnd_blk P 0 (Lp_pos P)) as [e R].
  pose proof (bridgeR en [] (blk P 0) (Forall_nil _) ltac:(rewrite blk_len; exact HE)) as B. rewrite R in B. eexists. exact B.
Qed.
Theorem conjO P s T : T = tE \/ T = t1 -> 1 <= s <= 2 * Lp P ->
  exists c, roundT (enc (phiO P s)) T = Some (enc (phiO P (s - 1)), T, c).
Proof. rewrite !phiO_hw. exact (reg_step true P (Some T) s). Qed.
