From L3 Require Import c1_to_z09_cross d40_to_r20_jumpc.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3k_phi lin3b1_jump lin3s7_blk lin3e15_cross lin3e15_ucls lin3z04_blk lin3z09_word.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3s7_cells lin3r20_jumpc lin3e15_cross lin3e15_ucls lin3c7_cross lin3z04_blk lin3z09_word lin3z09_cross.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
(* the landing test of cross (lin3z09_cross.landZ) in one pass over the bits of the landing number, without words.
   landZ reads the word, cuts it, compares the end and folds the canonicity automaton twice over the whole word.  Here the two automata run on the digits
   from the bottom until both are saturated (about ten digits); above that every digit is admissible and only pB and pC are counted.
     landY_ok : landY ... = Some (cu, hb) -> exists u, landZ A c P r = Some (u, hb) /\ cu = cellsW u *)

Fixpoint digs (n : nat) (t : N) : list ps := match n with O => [] | S n' => let '(d, t') := dsplit t in pairOf d :: digs n' t' end.
Lemma dsplit_val t : dsplit t = (t mod 4, t / 4).
Proof. pose proof (dsplit_ok t) as H. destruct (dsplit t) as [d t']. destruct H as [-> H]. f_equal; [apply (N.mod_unique _ _ t')|apply (N.div_unique _ _ _ d)]; lia. Qed.
Lemma digs_len n : forall t, length (digs n t) = n.
Proof. induction n as [|n IH]; intro t; [reflexivity|]. cbn [digs]. destruct (dsplit t). cbn [length]. rewrite IH. reflexivity. Qed.
Lemma div4S t h : t / 4 / 4 ^ N.of_nat h = t / 4 ^ N.of_nat (S h).
Proof. rewrite N.Div0.div_div, Nat2N.inj_succ, N.pow_succ_r'. reflexivity. Qed.
Lemma digs_snoc h : forall t, digs (S h) t = digs h t ++ [pairOf ((t / 4 ^ N.of_nat h) mod 4)].
Proof.
  induction h as [|h IH]; intro t.
  - cbn [digs]. rewrite dsplit_val. change (4 ^ N.of_nat 0) with 1. rewrite N.div_1_r. reflexivity.
  - change (digs (S (S h)) t) with (let '(d, t') := dsplit t in pairOf d :: digs (S h) t'). cbn [digs]. rewrite dsplit_val. cbv iota.
    pose proof (IH (t / 4)) as E. rewrite div4S in E. cbn [digs] in E. rewrite E. reflexivity.
Qed.
Lemma lowW_digs T h : lowW T h = rev (digs h (T / 4)).
Proof. induction h as [|h IH]; [reflexivity|]. rewrite lowW_S, digs_snoc, rev_app_distr, IH, div4S. reflexivity. Qed.

Section M.
Variable M : N.
Definition stR (ds : list ps) (r : option (N * N)) : option (N * N) := fold_left (fun r a => okF1 M a r) ds r.
Lemma okF_rev ds : forall v, okF M (rev ds ++ v) = stR ds (okF M v).
Proof. induction ds as [|a ds IH]; intro v; [reflexivity|]. cbn [rev]. rewrite <- app_assoc. cbn [app]. rewrite IH. reflexivity. Qed.
Definition isP (x : ps) : bool := match x with pDp | pBp => false | _ => true end.
Lemma pairOf_P d : isP (pairOf d) = true.
Proof. unfold pairOf. destruct (d =? 0), (d =? 1), (d =? 2); reflexivity. Qed.
Lemma digs_P n : forall t, forallb isP (digs n t) = true.
Proof. induction n as [|n IH]; intro t; [reflexivity|]. cbn [digs]. destruct (dsplit t). cbn [forallb]. rewrite pairOf_P, IH. reflexivity. Qed.
Lemma sat_ok ds : forall l s, forallb isP ds = true -> M <= l -> N.of_nat (length ds) <= s -> N.of_nat (length ds) <= M -> exists r, stR ds (Some (l, s)) = Some r.
Proof.
  induction ds as [|a ds IH]; intros l s HP Hl Hs HM; [eexists; reflexivity|]. cbn [forallb] in HP. apply andb_prop in HP as [Ha HP].
  cbn [length] in Hs, HM. unfold stR. cbn [fold_left okF1]. change (exists r, stR ds (okF1 M a (Some (l, s))) = Some r).
  cbn [okF1]. replace (M <=? l) with true by (symmetry; apply N.leb_le; exact Hl).
  destruct a; try discriminate Ha.
  1: replace (1 <=? s) with true by (symmetry; apply N.leb_le; lia); apply IH; auto; lia.
  all: destruct (N.leb_spec M s); apply IH; auto; lia.
Qed.
Fixpoint cS (ds : list ps) : N := match ds with [] => 0 | x :: v => ccl x + cS v end.
Lemma cellsW_app' a b : cellsW (a ++ b) = cellsW a + cellsW b.
Proof. induction a as [|x a IH]; [reflexivity|]. cbn [app cellsW]. rewrite IH. lia. Qed.
Lemma cS_rev ds : cellsW (rev ds) = cS ds.
Proof. induction ds as [|x ds IH]; [reflexivity|]. cbn [rev cS]. rewrite cellsW_app', IH. cbn [cellsW]. lia. Qed.

(* every digit admissible: count only *)
Fixpoint goC (n : nat) (t : positive) (nb nc : nat) {struct n} : nat * nat * N :=
  match n with
  | O => (nb, nc, Npos t)
  | S n' => match t with
    | xH => (nb, S nc, 0) | xO xH => (S nb, nc, 0) | xI xH => (nb, nc, 0)
    | xO (xO q) => goC n' q nb nc | xI (xO q) => goC n' q nb (S nc) | xO (xI q) => goC n' q (S nb) nc | xI (xI q) => goC n' q nb nc
    end
  end.
Lemma digs0 n : cS (digs n 0) = N.of_nat n.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [digs dsplit cS]. rewrite IH. change (ccl (pairOf 0)) with 1. lia. Qed.
Lemma dvS t n : t / 4 ^ N.of_nat (S n) = snd (dsplit t) / 4 ^ N.of_nat n.
Proof. rewrite dsplit_val. cbn [snd]. symmetry. apply div4S. Qed.
Lemma dv0 n : 0 / 4 ^ N.of_nat n = 0.
Proof. apply N.Div0.div_0_l. Qed.
Lemma goC_ok n : forall t nb nc nb' nc' r, goC n t nb nc = (nb', nc', r) ->
  r = Npos t / 4 ^ N.of_nat n /\ cS (digs n (Npos t)) + N.of_nat nc' + N.of_nat nb = N.of_nat n + N.of_nat nb' + N.of_nat nc.
Proof.
  induction n as [|n IH]; intros t nb nc nb' nc' r H.
  - cbn [goC] in H. injection H as <- <- <-. change (4 ^ N.of_nat 0) with 1. rewrite N.div_1_r. cbn [digs cS]. split; [reflexivity|lia].
  - rewrite dvS. cbn [goC] in H. cbn [digs].
    destruct t as [[q|q|]|[q|q|]|]; cbn [dsplit snd]; cbn [cS];
      first [destruct (IH _ _ _ _ _ _ H) as [E1 E2]; split; [exact E1|] | injection H as <- <- <-; rewrite dv0, digs0; split; [reflexivity|]];
      match goal with |- context [ccl (pairOf ?d)] => let v := eval vm_compute in (ccl (pairOf d)) in change (ccl (pairOf d)) with v end; lia.
Qed.
Definition satb (r : N * N) : bool := if M <=? fst r then M <=? snd r else false.
Fixpoint goG (n : nat) (t : N) (r1 r2 : N * N) (nb nc : nat) {struct n} : option (nat * nat * N) :=
  match n with
  | O => Some (nb, nc, t)
  | S n' =>
    if (if satb r1 then satb r2 else false) then Some (match t with N0 => (nb, nc, 0) | Npos p => goC n p nb nc end)
    else let '(d, t') := dsplit t in
      let x := pairOf d in
      match okF1 M x (Some r1), okF1 M x (Some r2) with
      | Some r1', Some r2' => goG n' t' r1' r2' (match x with pB => S nb | _ => nb end) (match x with pC => S nc | _ => nc end)
      | _, _ => None
      end
  end.
Lemma goG_ok n : N.of_nat n <= M -> forall t r1 r2 nb nc nb' nc' r, goG n t r1 r2 nb nc = Some (nb', nc', r) ->
  (exists x, stR (digs n t) (Some r1) = Some x) /\ (exists x, stR (digs n t) (Some r2) = Some x) /\
  r = t / 4 ^ N.of_nat n /\ cS (digs n t) + N.of_nat nc' + N.of_nat nb = N.of_nat n + N.of_nat nb' + N.of_nat nc.
Proof.
  induction n as [|n IH]; intros HM t r1 r2 nb nc nb' nc' r H.
  - cbn [goG] in H. injection H as <- <- <-. change (4 ^ N.of_nat 0) with 1. rewrite N.div_1_r. cbn [digs cS].
    split; [eexists; reflexivity|]. split; [eexists; reflexivity|]. split; [reflexivity|lia].
  - cbn [goG] in H. destruct (if satb r1 then satb r2 else false) eqn:Es.
    + assert (S0 : forall r0, satb r0 = true -> exists x, stR (digs (S n) t) (Some r0) = Some x).
      { intros [l s] Hs. unfold satb in Hs. cbn [fst snd] in Hs. destruct (N.leb_spec M l); [|discriminate]. apply N.leb_le in Hs.
        apply sat_ok; [apply digs_P|assumption| |]; rewrite digs_len; lia. }
      destruct (satb r1) eqn:E1; [|discriminate]. split; [apply S0; exact E1|]. split; [apply S0; exact Es|].
      injection H as H. destruct t as [|p].
      * injection H as <- <- <-. rewrite dv0, digs0. split; [reflexivity|lia].
      * exact (goC_ok (S n) p _ _ _ _ _ H).
    + rewrite dvS. cbn [digs]. destruct (dsplit t) as [d t'] eqn:Ed. cbn [snd]. cbv zeta in H.
      destruct (okF1 M (pairOf d) (Some r1)) as [r1'|] eqn:E1; [|discriminate]. destruct (okF1 M (pairOf d) (Some r2)) as [r2'|] eqn:E2; [|discriminate].
      destruct (IH ltac:(lia) _ _ _ _ _ _ _ _ H) as (I1 & I2 & I3 & I4).
      unfold stR. cbn [fold_left]. fold (stR (digs n t')). rewrite E1, E2. split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. cbn [cS].
      pose proof (pairOf_P d) as HP. destruct (pairOf d); try discriminate HP; cbn [ccl]; lia.
Qed.
End M.

(* the end of the word: pat = the letters from the bottom *)
Fixpoint strp (pat : list ps) (t : N) : option N :=
  match pat with [] => Some t | x :: pat' => let '(d, t') := dsplit t in if psb (pairOf d) x then strp pat' t' else None end.
Lemma psb_ok x y : psb x y = true -> x = y.
Proof. destruct x, y; try discriminate; reflexivity. Qed.
Lemma strp_ok pat : forall t t' n, strp pat t = Some t' -> digs (length pat + n) t = pat ++ digs n t' /\ t' = t / 4 ^ N.of_nat (length pat).
Proof.
  induction pat as [|x pat IH]; intros t t' n H; cbn [strp] in H.
  - injection H as <-. change (4 ^ N.of_nat (length [])) with 1. rewrite N.div_1_r. split; reflexivity.
  - cbn [length]. rewrite dvS. cbn [Nat.add digs]. destruct (dsplit t) as [d t1]. destruct (psb (pairOf d) x) eqn:E; [|discriminate].
    apply psb_ok in E. destruct (IH _ _ n H) as [I1 I2]. cbn [app snd]. rewrite E, I1. split; [reflexivity|exact I2].
Qed.
Lemma pseq_refl a : pseq a a = true.
Proof. induction a as [|x a IH]; [reflexivity|]. cbn [pseq]. rewrite IH. destruct x; reflexivity. Qed.

(* a class with its constants *)
Record cY := mkC { cC : ucl; cD : Z; cP : list ps; cN : nat; cK : N; cI : option (N * N); cO : option (N * N); cR : N }.
Definition mkY (M : N) (P : nat) (c : ucl) : cY :=
  mkC c (uD c) (rev (map unfz (uvi c))) (P - length (uvi c)) (N.of_nat (P - length (uvi c))) (okF M (uvi c)) (okF M (uvo c)) (RloG c P).
Definition landY (M : N) (y : cY) (Y0 : Z) (rm r : N) : option (N * bool) :=
  if rm =? ub (cC y) then if cR y <=? r then
  let Y := (Y0 + cD y)%Z in
  if (0 <=? Y)%Z then let '(d0, t0) := dsplit (Z.to_N Y) in
    if d0 =? 0 then
      match strp (cP y) t0 with
      | Some t1 =>
        match cI y, cO y with
        | Some r1, Some r2 =>
          match goG M (cN y) t1 r1 r2 0 0 with
          | Some (nb, nc, N0) => Some (cK y + ofn nb - ofn nc, false)
          | Some (nb, nc, Npos xH) => Some (cK y + ofn nb - ofn nc, true)
          | _ => None
          end
        | _, _ => None
        end
      | None => None
      end
    else None
  else None else None else None.

Lemma okSF_M M w : N.of_nat (length w) + 2 <= M -> (exists x, okF M w = Some x) -> okSF w = true.
Proof.
  intros HM [x Hx]. unfold okSF. pose proof (okF_ok M w HM) as H1. pose proof (okF_ok (N.of_nat (length w) + 2) w ltac:(lia)) as H2.
  rewrite Hx in H1. destruct (okGS w) as [[l sl]|]; [|contradiction]. destruct (okF (N.of_nat (length w) + 2) w); [reflexivity|contradiction].
Qed.
Theorem landY_ok M P c A r cu hb : (length (uvi c) <= P)%nat -> length (uvo c) = S (length (uvi c)) -> N.of_nat P + 4 <= M ->
  landY M (mkY M P c) (A - 4 * Z.of_N (r / 4))%Z (r mod 4) r = Some (cu, hb) -> exists u, landZ A c P r = Some (u, hb) /\ cu = cellsW u.
Proof.
  intros HmP Hlo HM. unfold landY, mkY, landZ. cbn [cC cD cP cN cK cI cO cR]. cbv zeta.
  destruct (r mod 4 =? ub c); [|discriminate]. destruct (RloG c P <=? r); [|discriminate].
  set (Y := (A - 4 * Z.of_N (r / 4) + uD c)%Z).
  destruct (0 <=? Y)%Z; [|discriminate]. set (Yn := Z.to_N Y) in *. clearbody Yn. clear Y. intro H.
  rewrite dsplit_val in H. destruct (Yn mod 4 =? 0); [|discriminate].
  destruct (strp (rev (map unfz (uvi c))) (Yn / 4)) as [t1|] eqn:Es; [|discriminate].
  destruct (okF M (uvi c)) as [r1|] eqn:EI; [|discriminate]. destruct (okF M (uvo c)) as [r2|] eqn:EO; [|discriminate].
  set (m := length (uvi c)) in *. set (k := (P - m)%nat) in *.
  destruct (goG M k t1 r1 r2 0 0) as [[[nb nc] rs]|] eqn:EG; [|discriminate].
  rewrite !ofn_eq in H.
  destruct (goG_ok M k ltac:(lia) _ _ _ _ _ _ _ _ EG) as (G1 & G2 & G3 & G4).
  destruct (strp_ok _ _ _ k Es) as [S1' S2']. rewrite length_rev, length_map in S1', S2'. fold m in S1', S2'.
  assert (Er : rs = Yn / 4 ^ N.of_nat (S P)).
  { rewrite G3, S2', N.Div0.div_div, <- N.pow_add_r, <- Nat2N.inj_add. replace (m + k)%nat with P by lia. apply div4S. }
  assert (Hu : lowWL Yn P = rev (digs k t1) ++ map unfz (uvi c)).
  { rewrite lowWL_eq, lowW_digs. replace P with (m + k)%nat by (clear - HmP k m; lia). rewrite S1', rev_app_distr, rev_involutive. reflexivity. }
  assert (Hlu : length (rev (digs k t1)) = k) by (rewrite length_rev; apply digs_len).
  assert (Hfs : firstn k (lowWL Yn P) = rev (digs k t1)) by (rewrite Hu, <- Hlu at 1; rewrite firstn_app, Nat.sub_diag, firstn_all; apply app_nil_r).
  assert (Hsk : skipn k (lowWL Yn P) = map unfz (uvi c)) by (rewrite Hu, <- Hlu at 1; rewrite skipn_app, Nat.sub_diag, skipn_all; reflexivity).
  assert (Hc : N.of_nat k + N.of_nat nb - N.of_nat nc = cellsW (rev (digs k t1))) by (rewrite cS_rev; (clear - G4 k m; lia)).
  assert (K1 : okSF (rev (digs k t1) ++ uvi c) = true).
  { apply (okSF_M M); [rewrite length_app, Hlu; fold m; (clear - HM HmP k m; lia)|]. rewrite okF_rev, EI. exact G1. }
  assert (K2 : okSF (rev (digs k t1) ++ uvo c) = true).
  { apply (okSF_M M); [rewrite length_app, Hlu, Hlo; (clear - HM HmP k m; lia)|]. rewrite okF_rev, EO. exact G2. }
  assert (Hp : 4 ^ N.of_nat (S P) <> 0) by (apply N.pow_nonzero; lia).
  pose proof (N.div_mod Yn _ Hp) as Dv. pose proof (N.mod_lt Yn _ Hp) as Dm. rewrite <- Er in Dv.
  rewrite Hfs, Hsk, pseq_refl, K1, K2.
  destruct rs as [|[q|q|]]; try discriminate H; injection H as <- <-; exists (rev (digs k t1)); (split; [|exact Hc]).
  - replace (Yn <? 2 * 4 ^ N.of_nat (S P)) with true by (symmetry; apply N.ltb_lt; (clear - Dm Dv Er Hp k m; lia)).
    replace (4 ^ N.of_nat (S P) <=? Yn) with false by (symmetry; apply N.leb_gt; (clear - Dm Dv Er Hp k m; lia)). reflexivity.
  - replace (Yn <? 2 * 4 ^ N.of_nat (S P)) with true by (symmetry; apply N.ltb_lt; (clear - Er; lia)).
    replace (4 ^ N.of_nat (S P) <=? Yn) with true by (symmetry; apply N.leb_le; (clear - Er; lia)). reflexivity.
Qed.
