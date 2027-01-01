(* A contact with a frozen word in general: the part that needs the tape in front, and the part behind. *)
From Coq Require Import List Arith NArith ZArith Bool Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require frozen_wake margin_small reading_step.
From L3 Require Import frozen_word digit_repair.
From L3 Require frozen_contact_table.
Import ListNotations machine_rules sweep_tape sweep_round register_round digit_pass frozen_wake register_jump frozen_word register_head
 register_state frozen_v register_cells margin_range margin_small frozen_contact_table digit_repair touch_word reading_step contact_child_words
 reading_table raw_register raw_table.
Local Open Scope nat_scope.

(* A contact that stops one pair further on, in the word without its first two turns *)
Definition opened t := match t with FromEven | FromV1 => true | _ => false end.
(* All that a contact asks of the tape to its right: a sleeping word with one life. It leaves N blanks, and three of them are the first round of a word that is
   opened further on. Single words, short words and ladder rungs are such objects. *)
Definition impact t (obj beh:side->side) N : Prop := exists Y far, if opened t
  then (forall r, obj r = fzV Y (far r)) /\ OneLife Y far beh (N-3)
  else (forall r, obj r = [S1]^^7 *> rs (T1::Y) (far r)) /\ OneLife Y far beh N.
Definition vacant t N := if opened t then N-3 else match t with FromOdd => N-6 | _ => N end.
Lemma contact_cost t Hd q I m g A B : 2 <= q -> Mg (sourceK t, Hd, q, I) m -> (BQ q <= m)%Z -> (0 <= g)%Z -> (Z.of_nat A <= Z.of_nat B + 16 * g + 1000)%Z ->
  let s := (sourceK t, Hd, q, I) in let a := next (contact t) s g in (16 * ivS a + Z.of_nat A <= 16 * ivS s + Z.of_nat B + Phi a - Phi s)%Z.
Proof.
  intros Q M D G C s a. pose proof (BQ_ge q). pose proof (four_pos q).
  assert (L : Law s (A - B) a).
  { apply next_cost; [exact (Mg_hok _ _ _ _ _ M)|lia|destruct t; cbn; lia|destruct t; cbn; lia|destruct t; cbn; lia| |lia].
    destruct Hd as [|h [|? ?]]; cbn [Mg] in M; [lia|destruct M as [Hh M]; nia|contradiction]. }
  unfold Law in L. lia.
Qed.
(* A word that is opened one pair further on wakes by the marker alone. *)
Lemma wake n V x Y far N beh : OneLife Y far beh N -> Raw K1 (S (S n)) x -> val K1 x = V -> (V mod 4 = 0)%Z ->
  exists x', Raw KE (S n) x' /\ (2 * val KE x' = 2 * pow (S (S n)) - 4 - V)%Z /\ Go true K1 x (fun r => rs (T1 :: Y) (far r)) KE x' (fun r => [S0]^^N *> beh r).
Proof.
  intros W R HV M.
  apply (touches K1 KE (S n) _ _ _ (fun K => (rev (List.tl K) ++ [], 0)) (fun v => 2 * v = 2 * pow (S (S n)) - 4 - V)%Z V); [|exact R|exact HV|].
  - intros y K l m r. stack M. intros _ E. cbn [List.tl]. rewrite app_nil_r. exact (life_open _ _ _ _ W _ _ l m r E).
  - intro K. stack M. cbn [List.tl]. cbn [contact vacant opened] in *; facts.
Qed.
(* The value that the repair of the digits behind the contact needs *)
Definition need t b : Z := match t, b with FromE, (0 | 1) => 0 | FromE, _ => 8 | _, _ => 24 end.
Lemma need_24 t b : (0 <= need t b <= 24)%Z.
Proof. destruct t, b as [|[|b]]; cbn [need]; lia. Qed.
Theorem row_contact t b N obj beh n V : accepts t b -> b <= 3 -> impact t obj beh N -> 8 <= N -> (V mod 4 = 0)%Z -> (need t b <= V <= 2 * pow (S (S n)))%Z ->
  (t = FromOdd -> V + 16 <= 2 * pow (S (S n)))%Z ->
  Step true (sourceK t) (contact t) b (N - vacant t N) (fun r => [S0]^^b *> obj r) (fun r => [S0]^^(vacant t N) *> beh r) (S (S n)) V.
Proof.
  intros Ac Hb (Y & far & T) HN M P Q x R HV. destruct t; cbn [accepts opened sourceK need] in *; destruct T as [EZ T].
  5,6: subst b; match goal with |- context[gives (contact ?t) ?b] =>
    apply (touches KV KE (S n) _ _ _ (fun K => let '(l, U) := top K in (U ++ [l + b + 2], 0)) (gives (contact t) b (N - N) (S (S n)) V) V);
    [|exact R|exact HV|];
    [intros [B lo] K l m r; stack M; intros Hy E; destruct (vend B lo _ Hy E) as (l1 & Kc & Ks & EK & L1 & HS & HW); injection EK as -> ->;
      apply (touch_walk _ _ _ _ _ _ HS); eapply evstep_trans; [exact (vend_s _ _ _ _ _ _ HW)|];
     rewrite stkL_stk, EZ, <- Str_app_assoc; refine (life_wakes _ (l1 + b + 2) Y far beh N (base l (3 + m)) (1 :: rev Kc) r _ T); destruct l1 as [|[|l1]]; [cbn; auto 9..|lia]
    |intro K; stack M; cbn [top List.hd List.tl]; cbn [contact vacant opened] in *; facts] end.
  - apply (touches KE KE (S n) _ _ _ (fun K => (aftE b (List.tl K), 0)) (gives (contact FromE) b (N - N) (S (S n)) V) V); [|exact R|exact HV|].
    + intros y K l m r. stack M. intros _ E. rewrite EZ. exact (touch_wakes b Y far beh N Hb T _ (c :: K) l m r ltac:(discriminate) E).
    + intro K. stack M. cbn [List.tl]. destruct b as [|[|[|[|b]]]]; [| | | |lia]; cbn [aftE]; cbn [contact vacant opened] in *; facts.
  - apply (touches K1 K1 (S n) _ _ _ (fun K => (aft1 (b / 2) (List.tl K), 0)) (gives (contact FromOdd) b (N - (N - 6)) (S (S n)) V) V); [|exact R|exact HV|].
    + intros y K l m r. stack M. intros _ E. rewrite EZ.
      pose proof (fun c0 h1 h2 => touch_dies c0 Y far beh N h1 h2 T (dig K1 y) (c :: K) l m r ltac:(discriminate) E) as G.
      destruct Ac as [-> | ->]; [apply (G 0)|apply (G 1)]; lia.
    + intro K. stack M. unfold aft1. specialize (Q eq_refl). cbn [List.tl].
      destruct Ac as [-> | ->]; cbn [Nat.div Nat.divmod fst Nat.sub gap_tail Nat.add]; cbn [contact vacant opened] in *; facts.
  - destruct (touches K1 K1 (S n) (S (S (S (n + 2)))) (fun r => [S0]^^b *> obj r) (fun r => rs (T1 :: Y) (far r))
      (fun K => (rev (List.tl (List.tl K)) ++ [b / 2 + List.hd 0 (List.tl K); b / 2; 0; 0; 2], 0))
      (fun v => v = 8 * (2 * pow (S (S n)) - 1 - V + Z.of_nat b))%Z V x) as (x1 & R1 & V1 & G1); [|exact R|exact HV| |].
    + intros y K l m r. stack M. intros _ E. rewrite EZ.
      pose proof (fun a H => frz_contact Y a (dig K1 y) c K l m (far r) H E) as G.
      destruct Ac as [-> | ->]; [specialize (G 0 ltac:(lia))|specialize (G 1 ltac:(lia))]; rewrite <- app_assoc in G; exact G.
    + intro K. stack M. cbn [List.tl List.hd]. destruct Ac as [-> | ->]; cbn [Nat.div Nat.divmod fst Nat.sub Nat.add]; cbn [contact vacant opened] in *; facts.
    + destruct (wake _ _ x1 _ _ _ _ T R1 V1 ltac:(lia)) as (x2 & R2 & V2 & G2). exists x2.
      replace (size (contact FromEven) (S (S n))) with (S (S (n + 2))) by (cbn; lia). split; [exact R2|].
      split; [|exact (go_trans _ _ _ _ _ _ _ _ _ _ G1 G2)].
      replace (n + 2) with (S (S n)) in V2 by lia. cbn [contact vacant opened] in *; nums. pows. lia.
  - subst b.
    destruct (one_blank n V x KV (fun r => [S0]^^1 *> obj r) (fun r => rs (T1 :: T0 :: T1 :: Y) (far r)) (or_intror eq_refl)) as (x1 & R1 & V1 & G1);
      [|exact R|exact HV|exact M|lia|].
    { intros y l K c m r Hy E. rewrite EZ. exact (markV y _ c m _ 1 ltac:(lia) Hy E). }
    destruct (one_blank (S n) (val KV x1) x1 K1 (fun r => rs (T1 :: T0 :: T1 :: Y) (far r)) (fun r => rs (T1 :: Y) (far r)) (or_introl eq_refl))
      as (x2 & R2 & V2 & G2); [|exact R1|reflexivity|pows; lia|pows; lia|].
    { intros y l K c m r Hy E. exact (markV y _ c m _ 1 ltac:(lia) Hy E). }
    destruct (wake n (val K1 x2) x2 _ _ _ _ T R2 eq_refl ltac:(pows; lia)) as (x3 & R3 & V3 & G3). exists x3.
    replace (size (contact FromV1) (S (S n))) with (S n) by (cbn; lia). split; [exact R3|].
    split; [|exact (go_trans _ _ _ _ _ _ _ _ _ _ G1 (go_trans _ _ _ _ _ _ _ _ _ _ G2 G3))].
    cbn [contact vacant opened] in *; nums. pows. lia.
Qed.
Theorem contact_raw t Hd q I N obj beh : let V := whole Hd q (I + Z.of_nat (bres I)) in hok Hd = true -> 2 <= q -> accepts t (bres I) ->
  impact t obj beh N -> 8 <= N -> (need t (bres I) <= V)%Z ->
  (V <= 4 * (Z.of_nat (length Hd) + 1) * p4 q - (if turn (contact t) then 16 else 0))%Z ->
  StepD true (sourceK t, Hd, q, I) obj beh N (next (contact t) (sourceK t, Hd, q, I) (Z.of_nat N)).
Proof.
  intros V HH Q A T N8 C U. destruct (bres_spec I) as (d & E & B).
  assert (EH : length Hd <= 1) by (destruct (hok_cases Hd HH) as [->|[->| ->]]; cbn; lia). pose proof (pow_dig q _ EH) as PW.
  assert (M : (V mod 4 = 0)%Z) by (unfold V, whole; rewrite fourS; lia).
  assert (EN : exists n, 2 * q + 1 + length Hd = S (S n)) by (exists (2 * q - 1 + length Hd); lia). destruct EN as [n EN].
  assert (W : N - (N - vacant t N) = vacant t N) by (destruct t; cbn [vacant opened]; lia).
  apply (land true (sourceK t) Hd q I (contact t) obj beh (N - vacant t N) N HH ltac:(lia) (fun _ => Q));
    [lia|destruct t; cbn [vacant opened]; lia|pose proof (need_24 t (bres I)); fold V; lia|left; destruct t; cbn [vacant opened]; lia|].
  rewrite W, EN in *.
  apply row_contact; try assumption; [lia|split; [exact C|destruct t; cbn [contact turn] in U; lia]|intros ->; cbn [contact turn] in U; lia].
Qed.

(* The incoming margin determines the new register before we
   choose the object that caused this contact. *)
Definition prepared t N s a :=
  exists Hd q I m, s=(sourceK t,Hd,q,I) /\ a=next (contact t) (sourceK t,Hd,q,I) (Z.of_nat N) /\
    2<=q /\ accepts t (bres I) /\ Mg (sourceK t,Hd,q,I) m /\
    (BQ q<=m)%Z /\ 8<=N.
Lemma impact_first t N s a obj beh A B :
  prepared t N s a -> isWord obj A -> A<=B+16*N+N.to_nat 1000 -> impact t obj beh N ->
  First s obj A beh B a.
Proof.
  intros (Hd & q & I & m & -> & -> & Q & Acc & M & L & R) O C T. split; [exact O|]. intros W G HR. split.
  - refine (contact_cost t Hd q I m _ _ _ Q M L _ _); lia.
  - pose proof (BQ_ge q). pose proof (four_pos q). destruct (bres_spec I) as (_ & _ & B4).
    destruct (contact_raw t Hd q I N obj beh (proj1 HR) Q Acc T ltac:(lia)) with (x:=W) (G:=G)
      as (W1 & G1 & j & R1 & _ & Run);
      [| |exact HR|].
    1,2: pose proof (need_24 t (bres I)); unfold whole; rewrite fourS; destruct (turn (contact t)); destruct Hd as [|h [|? ?]]; cbn [Mg length] in *;
      [lia|destruct M as [Hh M]; destruct h as [|[|h]]; lia|contradiction|lia|destruct M as [Hh M]; destruct h as [|[|h]]; lia|contradiction].
    exists W1, G1, j. exact (conj R1 (fun l n r => moves_any _ _ _ (Run l n r))).
Qed.

(* A life makes no cells: the gap in front of what is left is the difference of the two lengths. *)
Lemma life_cells Y far beh N m n : OneLife Y far beh N -> isWord far m -> isWord beh n -> N+n=rl Y+m+5.
Proof.
  intros L (a & Ea & <-) (b & Eb & <-).
  assert (H : forall l r : side, (B, ([0;1;1;0;0]%sym *> l, S0, ([S1]^^7 ++ flat (T1::Y) ++ a) *> r)) -[tm]->* (C, ([0;0]%sym *> l, S1, ([S0] ++ flat [T1;T1] ++ [S0]^^N ++ b) *> r))).
  { intros l r. pose proof (life_wakes [S0] 1 _ _ _ _ (base l 0) [0] r ltac:(cbn; auto) L) as W. rewrite Ea, Eb, rs_flat in W. unfold CBr, CHr in W. cbn in W |- *. rewrite !Str_app_assoc. exact W. }
  apply tape_width.conserve in H. rewrite !length_app, !flat_len, !tape_width.len_p1 in H. cbn [length rl rtl] in H. change (@length Sym) with (@length sym) in H. clear - H. lia.
Qed.
(* The word of a stopped register is an object for every contact. Behind an even gap on the side t1, and one blank on the side V,
   the register opens it one pair further on and leaves a train one size smaller. *)
Theorem word_impact t v T p Y U n g obj : let u := train_size t p in
  T=tE \/ T=t1 -> 1<=p -> (u<p -> 2<=u) -> (rin v [0] (blk p (Lp p-2)),tin v T (blk p (Lp p-2))) = (Tp::T1::Y,U) ->
  n+rl (Tp::T1::Y)+tlen U = 8*Lp u+4*p+3+closing v T ->
  (forall r, obj r = [S1]^^7 *> rs (T1::Y) (tc U *> [S0]^^(n+g) *> r)) -> impact t obj (train (endW v T) u g) (6*Lp u).
Proof.
  intros u HT Hp Hu E H O.
  assert (Full : u=p -> OneLife Y (fun r => tc U *> [S0]^^(n+g) *> r) (train (endW v T) u g) (6*Lp u)).
  { intros ->. exact (first_life v T p 0 Y U n (6*Lp p) g HT (le_S _ _ (le_n 0)) Hp E ltac:(lia) ltac:(lia)). }
  assert (Open : u=p-1 -> u<p -> exists Y2, (forall r, obj r = fzV Y2 (tc U *> [S0]^^(n+g) *> r)) /\ OneLife Y2 (fun r => tc U *> [S0]^^(n+g) *> r) (train (endW v T) u g) (6*Lp u-3)).
  { intros Eu Lu. specialize (Hu Lu). replace p with (S u) in E by lia.
    destruct (next_open v T u ltac:(lia)) as (Y2 & U2 & E2 & E1). rewrite fresh_blk in E2. rewrite E in E1. injection E1 as -> ->.
    exists Y2. split; [exact O|]. cbn [rl rtl] in H. pose proof (register_climb.Lp_ge u) as L.
    exact (first_life v T u 1 Y2 U2 n (6*Lp u-3) g HT (le_n 1) Hu E2 ltac:(cbn [rl rtl]; lia) ltac:(lia)). }
  destruct t; cbn [train_size] in *.
  1,2,5,6: exact (ex_intro _ Y (ex_intro _ _ (conj O (Full eq_refl)))).
  all: destruct (Open eq_refl ltac:(unfold u; lia)) as (Y2 & X); exact (ex_intro _ Y2 (ex_intro _ _ X)).
Qed.
(* A register wakes the word of a stopped one, whatever the ending of the word is, and reads the train in it and the end behind it.
   The wake uses n blanks behind the word, and g more follow. *)
Theorem word_wakes t v T p Y U n g s x d y obj : let u := train_size t p in
  T=tE \/ T=t1 -> 1<=p -> (u<p -> 2<=u) -> (rin v [0] (blk p (Lp p-2)),tin v T (blk p (Lp p-2))) = (Tp::T1::Y,U) ->
  n+rl (Tp::T1::Y)+tlen U = 8*Lp u+4*p+3+closing v T ->
  prepared t (6*Lp u) s x -> Train x (dtsN u) d -> Read d (endW v T) (N.of_nat g) y ->
  (forall r, obj r = [S1]^^7 *> rs (T1::Y) (tc U *> [S0]^^(n+g) *> r)) -> StepOKL s obj (8*Lp u+4*p+9+closing v T+g) y.
Proof.
  intros u HT Hp Hu E H Pre Tr En O. pose proof (StepOKL_trans _ _ _ _ _ _ _ Tr En) as Two. rewrite Nat2N.id, dts_dtsN in Two.
  assert (Cl : 5<=closing v T<=10) by (unfold closing; destruct v, HT as [-> | ->]; cbn; lia).
  assert (Lu : 4*p+30<=88*Lp u+200) by (pose proof (register_climb.Lp_ge u); unfold u in *; destruct t; cbn [train_size] in *; lia).
  refine (first_join _ _ _ _ _ _ _ (impact_first t _ _ _ _ (train (endW v T) u g) _ (tlenN (dtsN u)+(length (cells (endW v T))+g)) Pre _ _ _) Two).
  - exists ([S1]^^7 ++ flat (T1::Y) ++ tc U ++ [S0]^^(n+g)). split; [intro r; rewrite O, rs_flat, !Str_app_assoc; reflexivity|].
    rewrite !length_app, !tape_width.len_p1, flat_len. unfold tlen in H. cbn [rl rtl] in *. lia.
  - change (N.to_nat 1000) with 1000. lia.
  - exact (word_impact t v T p Y U n g _ HT Hp Hu E H O).
Qed.
(* The word fzB of size p behind a gap that its wake charges. *)
Lemma frozen_wakes t s p g x d y : let u := train_size t p in let n := wakeNeed u p in charge p u g -> prepared t (6*Lp u) s x ->
  Train x (dtsN u) d -> Read d Short (g-n) y -> StepOKL s (fun r => fzB p ([S0]^^(N.to_nat g) *> r)) (fzcl p+N.to_nat g+6) y.
Proof.
  intros u n (U1 & U2 & Gn) Pre Tr En. fold n in Gn. assert (P : 1<=p<=S u) by (unfold u in *; destruct t; cbn [train_size] in *; lia).
  pose proof (wake_room u p (proj2 P)) as Len. fold n in Len.
  rewrite <- (N2Nat.id (g-n)) in En. replace (N.to_nat g) with (N.to_nat n+N.to_nat (g-n)) by lia.
  replace (fzcl p+(N.to_nat n+N.to_nat (g-n))+6) with (8*Lp u+4*p+9+closing false tE+N.to_nat (g-n)) by (cbn [closing tlen tc length]; lia).
  apply (word_wakes t false tE p (fzr p) tE (N.to_nat n) (N.to_nat (g-n)) s x d y _ (or_introl eq_refl)); try assumption;
    [exact (proj1 P)|exact (f_equal2 pair (eq_sym (fzr_eq p)) eq_refl)| |reflexivity].
  rewrite fzcl_eq in Len. cbn [closing tlen tc length]. fold u. lia.
Qed.
