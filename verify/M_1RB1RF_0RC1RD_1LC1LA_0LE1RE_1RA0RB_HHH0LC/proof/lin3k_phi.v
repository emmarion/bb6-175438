From L3 Require Import r_to_t_count.
From BusyCoq Require Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round.
Import lin3r_rules lin3r_round lin3r_count lin3t_round lin3t_count.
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
Lemma addLast_false D : addLast false D = D.
Proof. reflexivity. Qed.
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
  - fold (stk (d :: D)).
    replace (repeat Tp v ++ T1 :: tl0 W) with (dt (S v) ++ tl0 W) by (cbn [dt]; rewrite <- app_assoc; reflexivity).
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
  change (roundT (Tp :: T1 :: enc (H ++ Y)) T) with (rest [3] (enc (H ++ Y)) T).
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
    + replace (rho =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
      destruct (Nat.leb_spec rho l).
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
Theorem conjE P rho T : T = tE \/ T = t1 -> 1 <= rho < Lp P ->
  exists c, roundT (enc (phiE P rho)) T = Some (enc (phiE P (rho - 1)), T, c).
Proof.
  intros HT Hr. destruct (rnd_blk P rho ltac:(lia)) as [e He].
  pose proof (bridge [] (blk P rho) T (Forall_nil _) HT) as HB. rewrite He in HB. cbn [app] in HB.
  unfold predw in HB. replace (rho =? 0) with false in HB by (symmetry; apply Nat.eqb_neq; lia).
  eexists. unfold phiE. exact HB.
Qed.
Theorem ovfE P T : T = tE \/ T = t1 ->
  exists c, roundT (enc (phiE P 0)) T = Some (enc (3 :: dg (blk P (Lp P - 1)) ++ [0]), T, c).
Proof.
  intros HT. destruct (rnd_blk P 0 (Lp_pos P)) as [e He].
  pose proof (bridge [] (blk P 0) T (Forall_nil _) HT) as HB. rewrite He in HB. cbn [app] in HB.
  eexists. unfold phiE. exact HB.
Qed.
Theorem conjO P s T : T = tE \/ T = t1 -> 1 <= s <= 2 * Lp P ->
  exists c, roundT (enc (phiO P s)) T = Some (enc (phiO P (s - 1)), T, c).
Proof.
  intros HT Hs. destruct (odd_step P s Hs) as (h & r & Hh & Hr & A & B).
  rewrite !phiO_hw, A, B. cbn [fst snd]. rewrite bridge by (exact HT || (constructor; [lia|constructor])).
  destruct (rnd_blk _ _ Hr) as [e E]. rewrite E. eexists. destruct (r =? 0); reflexivity.
Qed.
Theorem shedO P T : roundT (enc (phiO P 0)) T = Some (enc (1 :: 0 :: dg (blk P (Lp P - 1)) ++ [0]), T, 0).
Proof. reflexivity. Qed.
Fixpoint cz (p : nat) : nat := match p with O => 0 | S p' => cz p' + Lp p' + 1 end.
Lemma blk_cz p : cz p < Lp p /\ blk p (cz p) = repeat pC p.
Proof.
  induction p as [|p [IH1 IH2]]; [split; [cbn; lia | reflexivity]|].
  split; [cbn [cz Lp]; lia|].
  cbn [cz]. rewrite (blkS_C p) by lia. replace (cz p + Lp p + 1 - Lp p - 1) with (cz p) by lia.
  rewrite IH2. reflexivity.
Qed.
Lemma dg_repC p : dg (repeat pC p) = repeat 0 (2 * p).
Proof.
  induction p as [|p IH]; [reflexivity|]. cbn [repeat dg pdig]. rewrite IH.
  replace (2 * S p) with (S (S (2 * p))) by lia. reflexivity.
Qed.
Lemma enc_rep0 k : enc (repeat 0 k) = repeat T0 k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.
Lemma qf_rep0 k : qf (repeat T0 k) (0%Z, 1%Z) = (0%Z, ((-2) ^ Z.of_nat k)%Z).
Proof.
  induction k as [|k IH]; [reflexivity|].
  change (qf (repeat T0 (S k)) (0%Z, 1%Z)) with (qstep T0 (qf (repeat T0 k) (0%Z, 1%Z))).
  rewrite IH. cbn [qstep]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. f_equal; ring.
Qed.
Lemma pT_01 T : T = tE \/ T = t1 -> pT T = (0%Z, 1%Z).
Proof. intros [-> | ->]; reflexivity. Qed.
Lemma QT_2zeros k T : T = tE \/ T = t1 ->
  fst (QT (enc (2 :: repeat 0 k)) T) = (2 + 4 * (-2) ^ Z.of_nat k)%Z.
Proof.
  intro HT. unfold QT. rewrite (pT_01 T HT).
  change (enc (2 :: repeat 0 k)) with (Tp :: T1 :: enc (repeat 0 k)). rewrite enc_rep0.
  change (qf (Tp :: T1 :: repeat T0 k) (0%Z, 1%Z)) with (qstep Tp (qstep T1 (qf (repeat T0 k) (0%Z, 1%Z)))).
  rewrite qf_rep0. cbn [qstep fst]. ring.
Qed.
Lemma Lp_Z p : (3 * Z.of_nat (Lp p) = 4 ^ Z.of_nat (S p) - 1)%Z.
Proof.
  induction p as [|p IH]; [reflexivity|].
  cbn [Lp]. rewrite Nat2Z.inj_add, Nat2Z.inj_mul. rewrite (Nat2Z.inj_succ (S p)), Z.pow_succ_r by lia. lia.
Qed.
Lemma cz_Z p : (9 * Z.of_nat (cz p) = 4 ^ Z.of_nat (S p) - 4 + 6 * Z.of_nat p)%Z.
Proof.
  induction p as [|p IH]; [reflexivity|].
  cbn [cz]. rewrite !Nat2Z.inj_add. pose proof (Lp_Z p) as HL.
  rewrite (Nat2Z.inj_succ (S p)), Z.pow_succ_r by lia. rewrite Nat2Z.inj_succ. lia.
Qed.
Lemma pow_m2_even k : ((-2) ^ Z.of_nat (2 * k) = 4 ^ Z.of_nat k)%Z.
Proof. rewrite Nat2Z.inj_mul, Z.pow_mul_r by lia. reflexivity. Qed.
Lemma QE_lin P T : T = tE \/ T = t1 -> forall rho, rho < Lp P ->
  fst (QT (enc (phiE P rho)) T) = (fst (QT (enc (phiE P 0)) T) + 3 * Z.of_nat rho)%Z.
Proof.
  intros HT rho. induction rho as [|rho IH]; intro Hr; [cbn; ring|].
  destruct (conjE P (S rho) T HT ltac:(lia)) as [c Hc]. apply roundT_q in Hc.
  replace (S rho - 1) with rho in Hc by lia.
  unfold shiftq in Hc. apply (f_equal fst) in Hc. cbn [fst] in Hc. rewrite IH in Hc by lia. lia.
Qed.
Lemma QO_lin P T : T = tE \/ T = t1 -> forall s, s <= 2 * Lp P ->
  fst (QT (enc (phiO P s)) T) = (fst (QT (enc (phiO P 0)) T) + 3 * Z.of_nat s)%Z.
Proof.
  intros HT s. induction s as [|s IH]; intro Hr; [cbn; ring|].
  destruct (conjO P (S s) T HT ltac:(lia)) as [c Hc]. apply roundT_q in Hc.
  replace (S s - 1) with s in Hc by lia.
  unfold shiftq in Hc. apply (f_equal fst) in Hc. cbn [fst] in Hc. rewrite IH in Hc by lia. lia.
Qed.
Theorem QE P rho T : T = tE \/ T = t1 -> rho < Lp P ->
  (3 * fst (QT (enc (phiE P rho)) T) = -7 * 4 ^ Z.of_nat (S P) - 6 * Z.of_nat (S P) + 16 + 9 * Z.of_nat rho)%Z.
Proof.
  intros HT Hr. destruct (blk_cz P) as [Hc1 Hc2].
  pose proof (QE_lin P T HT rho Hr) as H1. pose proof (QE_lin P T HT (cz P) Hc1) as H2.
  unfold phiE in H2 at 1. rewrite Hc2, dg_repC in H2.
  replace (2 :: repeat 0 (2 * P) ++ [0]) with (2 :: repeat 0 (S (2 * P))) in H2
    by (rewrite <- repeat_cons; reflexivity).
  rewrite QT_2zeros in H2 by exact HT.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r, pow_m2_even in H2 by lia.
  pose proof (cz_Z P) as H3. rewrite (Nat2Z.inj_succ P), Z.pow_succ_r in * by lia. lia.
Qed.
Theorem QO P s T : T = tE \/ T = t1 -> s <= 2 * Lp P ->
  (3 * fst (QT (enc (phiO P s)) T) = 8 * 4 ^ Z.of_nat (S P) - 6 * Z.of_nat (S P) + 10 + 9 * Z.of_nat s)%Z.
Proof.
  intros HT Hs. destruct (blk_cz P) as [Hc1 Hc2].
  pose proof (QO_lin P T HT s Hs) as H1. pose proof (QO_lin P T HT (cz (S P)) ltac:(cbn [cz]; lia)) as H2.
  unfold phiO in H2 at 1. cbn [cz] in H2.
  replace (cz P + Lp P + 1 =? 0) with false in H2 by (symmetry; apply Nat.eqb_neq; lia).
  replace (cz P + Lp P + 1 <=? Lp P) with false in H2 by (symmetry; apply Nat.leb_gt; lia).
  replace (cz P + Lp P + 1 - Lp P - 1) with (cz P) in H2 by lia.
  rewrite Hc2, dg_repC in H2.
  replace (2 :: 0 :: repeat 0 (2 * P) ++ [0]) with (2 :: repeat 0 (2 * S P)) in H2
    by (replace (2 * S P) with (S (S (2 * P))) by lia; cbn [repeat]; rewrite <- repeat_cons; reflexivity).
  rewrite QT_2zeros, pow_m2_even in H2 by exact HT.
  pose proof (cz_Z (S P)) as H3. cbn [cz] in H3. rewrite !Nat2Z.inj_add in H3.
  rewrite (Nat2Z.inj_succ (S P)), Z.pow_succ_r in H3 by lia. lia.
Qed.
Theorem shedO_machine P T l0 n r :
  cfgR l0 n (enc (phiO P 0)) (tc T *> r) -[tm]->+
  cfgR l0 (3 + n) (enc (1 :: 0 :: dg (blk P (Lp P - 1)) ++ [0])) (tc T *> r).
Proof. exact (roundT_sound _ _ _ _ _ l0 n r (shedO P T)). Qed.
Definition phi_ (x : ps) : nat := match x with pA | pB | pBp => 1 | _ => 0 end.
Definition plo (x : ps) : nat := match x with pA | pC => 0 | pB | pD => 1 | _ => 2 end.
Definition tailOf (lo : nat) : tailT := match lo with O => t11 | 1 => t011 | _ => t0011 end.
Definition vbody (H : list nat) (w : list ps) : list nat := 2 :: H ++ dg (removelast w) ++ [phi_ (last w pA)].
Definition vbodyc (c : bool) (H : list nat) (w : list ps) : list nat :=
  addLast c (2 :: H) ++ dg (removelast w) ++ [phi_ (last w pA)].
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
  let '(w', c, e) := rnd (w ++ [x]) in Some (enc (vbodyc c H w'), vtail w', if e then 4 else 0).
Proof.
  intro HH. unfold vbody, vtail, rnd. rewrite removelast_snoc, last_snoc, roundT_head by exact HH.
  rewrite enc_app, rndc_cat, last_round.
  rewrite (rest_prefix w _ _ (cy x) _ _ _ (fun _ => rest_last x)) by discriminate.
  destruct (rndc (cy x) w) as [[w' c] e]. unfold vbodyc. rewrite inc_head_addLast.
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
Theorem conjVE P rho : 1 <= P -> 1 <= rho < Lp P ->
  exists c, roundT (enc (fst (phiVE P rho))) (snd (phiVE P rho)) =
            Some (enc (fst (phiVE P (rho - 1))), snd (phiVE P (rho - 1)), c).
Proof.
  intros HP Hr. unfold phiVE; cbn [fst snd].
  destruct (blk_split P rho HP) as (w & x & Hw). rewrite Hw.
  rewrite (bridgeV [] w x (Forall_nil _)), <- Hw.
  destruct (rnd_blk P rho ltac:(lia)) as [e He]. rewrite He. eexists. unfold predw.
  replace (rho =? 0) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity.
Qed.
Theorem ovfVE P : 1 <= P ->
  exists c, roundT (enc (fst (phiVE P 0))) (snd (phiVE P 0)) =
            Some (enc (vbodyc true [] (blk P (Lp P - 1))), vtail (blk P (Lp P - 1)), c).
Proof.
  intros HP. unfold phiVE; cbn [fst snd].
  destruct (blk_split P 0 HP) as (w & x & Hw). rewrite Hw.
  rewrite (bridgeV [] w x (Forall_nil _)), <- Hw.
  destruct (rnd_blk P 0 (Lp_pos P)) as [e He]. rewrite He. eexists. reflexivity.
Qed.
Definition phiVO (P s : nat) : list nat * tailT :=
  (vbody (fst (phiVO_hw P s)) (snd (phiVO_hw P s)), vtail (snd (phiVO_hw P s))).
Theorem conjVO P s : 1 <= P -> 1 <= s <= 2 * Lp P ->
  exists c, roundT (enc (fst (phiVO P s))) (snd (phiVO P s)) =
            Some (enc (fst (phiVO P (s - 1))), snd (phiVO P (s - 1)), c).
Proof.
  intros HP Hs. destruct (odd_step P s Hs) as (h & r & Hh & Hr & A & B).
  unfold phiVO. rewrite A, B. cbn [fst snd].
  destruct (blk_split P r HP) as (w & x & Hw). rewrite Hw, bridgeV, <- Hw by (constructor; [lia|constructor]).
  destruct (rnd_blk _ _ Hr) as [e E]. rewrite E. eexists. destruct (r =? 0); reflexivity.
Qed.
Theorem shedVO P : exists c, roundT (enc (fst (phiVO P 0))) (snd (phiVO P 0)) =
  Some (enc (1 :: 0 :: dg (removelast (blk P (Lp P - 1))) ++ [phi_ (last (blk P (Lp P - 1)) pA)]),
        snd (phiVO P 0), c).
Proof. exists 0. reflexivity. Qed.
