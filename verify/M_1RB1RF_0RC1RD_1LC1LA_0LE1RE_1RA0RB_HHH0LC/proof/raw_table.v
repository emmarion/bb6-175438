(* The table of readings on raw digits: three mechanisms. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require contact_end_word digit_pass digit_sum machine_rules margin_range register_head register_jump register_round register_state sweep_round
  sweep_tape tape_walk reading_table.
From L3 Require Import digit_repair.
From L3 Require Import raw_register.
Import ListNotations.
Import machine_rules sweep_tape sweep_round register_round register_jump tape_walk digit_pass digit_sum register_head register_state contact_end_word
 digit_repair margin_range reading_table.
Local Open Scope nat_scope.
(* A V register with two or three blanks in front of one of three end words *)
Inductive VPiece := VMark | VDb | VDd.
Definition rightPair p := match p with VDd => true | _ => false end.
Definition endTail p := match p with VMark => tE | _ => t1 end.
Definition pieceCells p := match p with VMark => mk6 | VDb => Db | VDd => Dd end.
Definition suffixV p l g := match p with
  | VMark => [l + (g + 3); 0]
  | VDb => [l + (g + 2); 0; 2; 0]
  | VDd => [l + (g + 2); 0; 0; 0] end.
(* A V register whose stack ends in the digit l meets one of the end words behind g blanks: one crossing and the way back.
   The stack K stays, and l, the gap and the word become the digits suffixV. *)
Lemma touchV p l K B lo Ks g : l <= 1 -> 2 <= g <= 3 -> dsc [] B = DEnd Ks -> Vend lo l Ks K ->
  forall a n r, cfgR a n (enc (2 :: B)) (tc (tailOf lo) *> [S0]^^g *> pieceCells p *> [S0]^^4 *> r) -[tm]->+
    cfgR a (3 + n) (enc (2 :: rev K ++ suffixV p l g)) (tc (tipD (rightPair p) (endTail p) 2) *> r).
Proof.
  intros Hl Hg HS HV a n r. apply (touch_walk _ _ _ _ _ _ HS). eapply evstep_trans; [exact (vend_s _ _ _ _ _ _ HV)|]. destruct p.
  - pose proof (low_mark l g (K ++ [1]) (base a (3 + n)) r Hl ltac:(lia)) as W. rewrite rev_app_distr in W. destruct g as [|[|[|[|g]]]]; try lia; exact W.
  - eapply evstep_trans; [exact (v_Db l g _ _ _ Hl Hg)|].
    pose proof (push_run ([2; 0; l + (g + 2)] ++ K) 0 [] a (3 + n) (tc t1 *> r)) as W. rewrite rev_app_distr, <- app_assoc in W. exact W.
  - eapply evstep_trans; [exact (v_Dd l g _ _ _ Hl Hg)|].
    pose proof (walk_back_end (([0; 0; 0; l + (g + 2)] ++ K) ++ [1]) (base a (3 + n)) (tc t0011 *> r) ltac:(discriminate)) as W. rewrite !rev_app_distr in W. exact W.
Qed.
(* The steps at a cell in front of the word Dv: the word turns into digits of the register. *)
Lemma c_k12dv : forall l r, l {{B}}> [S1; S1;S1;S1;S0;S1;S1;S1;S1;S1;S1; S0;S0;S0;S0] *> r -[tm]->*
                            l {{C}}> [S1;S0; S0;S0;S0;S1;S1;S1; S1;S1;S1; S1;S1;S1; S1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma k12dv_contact l K r : CBr l K [] ([S1] *> Dv *> [S0]^^4 *> r) -[tm]->* CHr l K [Tp; Tp; T1; T0; T0] ([S1] *> r).
Proof. unfold CBr, CHr, Dv. cbn [ls rs rc lpow Str_app app]. exact (c_k12dv (ls l K) r). Qed.
(* THE LAW of a row e behind b blanks, with u blanks used up behind the object: `more e` pairs of digits come, one digit less if the value is reflected. *)
Definition size e n := if turn e then n + 2 * more e - 1 else n + 2 * more e.
Definition gives e b u n V V' : Prop :=
  (if turn e then 2 * (V' + Z.of_nat u) = p4 (more e) * (2 * pow n - V + Z.of_nat b) + plus e
   else V' + Z.of_nat u = p4 (more e) * (V - Z.of_nat b) + plus e)%Z.
(* A register of n digits and value V meets the object: afterwards it has the kind, the length and the value that the row e gives. *)
Definition Step p k e b u obj beh n V := forall x, Raw k n x -> val k x = V ->
  exists x', Raw (kind e) (size e n) x' /\ gives e b u n V (val (kind e) x') /\ Go p k x obj (kind e) x' beh.
Ltac tables w b e := destruct w; destruct b as [|[|[|[|b]]]]; cbn [reads]; intros H; try discriminate H; try lia; apply Some_inj in H; subst e.
Ltac nums := unfold size, gives in *; cbn [turn kind more plus] in *; rewrite ?p4_0, ?p4_1, ?p4_2, ?p4_3 in *.
Ltac facts := unfold Raw, val, dig; cbn [isV kind bodyD fst snd]; rewrite <- ?app_assoc; cbn [app];
  match goal with |- context[Inv (rev ?K ++ ?F)] => let I := fresh in let V := fresh in destruct (stack_sums K F) as [I V]; [crunch|];
    rewrite V, ?length_app, ?length_rev; cbn [length] in *;
    split; [split; [lia|split; [nums; lia|exact I]]|nums; clear I V; totals; lia] end.
(* 1. The word already is the next digits of the register. *)
Lemma step_any p k e b u obj beh n V : Step p k e b u obj beh n V -> Step false k e b u obj beh n V.
Proof. intros S x R HV. destruct (S x R HV) as (y & A & B & j & G). exists y. split; [exact A|]. split; [exact B|]. exists j.
intros. exact (moves_any _ _ _ (G l n0 r)). Qed.
Definition ends w g := match w with Mark => [g; 0] | Short => [g; 0; 1; 0] | Long => [g; 0; 0; 0; 1; 0] | Wide => [g; 1; 0] end.
(* A register of kind KE at any word, and every register that stands right at the mark: the machine does not move at all.
   The cells of the word, read as digits, are the new end of the register. *)
Lemma row_digits k w b e n V : reads k w b = Some e -> k = KE \/ w = Mark /\ b = 0 -> b <= 3 -> (Z.of_nat b <= V)%Z ->
  Step false k e b 0 (fun r => [S0]^^b *> cells w *> r) (fun r => r) n V.
Proof.
  intros H C Hb P [D lo] (Hl & L & HI) HV. unfold val, fs in HV.
  destruct (sums _ HI) as (_ & T & S). rewrite L in S.
  destruct (digits_app (dig k (D, lo)) (ends w b) HI) as [I1 I2]; [destruct w; cbn [ends]; crunch|].
  exists (match kind e, k with KV, KV => (D ++ [lo; 0], 0) | KV, _ => (D ++ [b; 0; 0; 0], 1) | _, _ => (D ++ ends w b, 0) end). revert H.
  destruct k; [tables w b e|destruct C as [|[-> ->]]; [discriminate|]; intro H; apply Some_inj in H; subst e..].
  all: unfold Raw, val, dig in *; cbn [isV kind bodyD fst snd ends] in *; rewrite <- ?app_assoc in *; cbn [app] in *; rewrite I2; rewrite ?length_app in *;
    cbn [length] in *; (split; [split; [lia|split; [nums; lia|exact I1]]|split; [nums; crunch|]]).
  all: exists 0; intros; unfold cfgD, cfgR, CHr; cbn [isV kT tipD fst snd]; change (2 :: D ++ ?F) with ((2 :: D) ++ F); rewrite enc_app, rs_app;
    try (destruct lo as [|[|[|lo]]]; [| | |lia]); apply evstep_refl.
Qed.
Ltac stack M := let S1 := fresh in intros (A & S1 & S2 & S3);
  match goal with K : list nat |- _ => destruct K as [|[|f] K]; [contradiction| |rewrite M in S3; lia];
    destruct K as [|c K]; [discriminate S2|clear S3] end.
Lemma mark_even l K r : CBr l (3 :: K) [] (tc t1 *> mk6 *> [S0]^^4 *> r) -[tm]->* CHr l K [Tp; T1; T1; T0] (tc t1 *> r).
Proof. unfold CBr, CHr. cbn [ls]. set (L := ls l K). cbv [mk6 tc rc rs repeat app lpow Str_app]. es' & L r. Qed.
Tactic Notation "touch" constr(d) uconstr(Dg) constr(p) uconstr(Dr) uconstr(C) :=
  match goal with E : dsc _ _ = _ |- _ => refine (even_touch d _ _ _ _ Dg p Dr _ _ E C _ _ _); [lia|discriminate] end.
(* 2. One pass to the end of the stack of a register with one cell on its side, and one contact there. *)
Definition behind w b := match w with
    Mark => if b =? 2 then [1; 1; 0] else [2 + b / 2; 0; 0]
  | Short => [b / 2; 0; 2; 0; 0]
  | Long => [b / 2; 0; 0; 0; 2; 0]
  | Wide => [1; 2; 0; 0] end.
(* A register of kind K1 first turns until its stack is ready, without reading a blank. Then the machine crosses it to the end, meets the word
   behind b blanks and comes back: the gap and the word are now the digits `behind`, and four blanks behind the word are used up. *)
Lemma row_side w b e n V : reads K1 w b = Some e -> w <> Mark \/ b <> 0 -> b <= 3 -> (V mod 4 = 0)%Z -> (least K1 w b <= V)%Z ->
  (plus e = 28 -> V + 8 <= 2 * pow (S (S n)))%Z -> Step true K1 e b 4 (fun r => [S0]^^b *> cells w *> [S0]^^4 *> r) (fun r => r) (S (S n)) V.
Proof.
  intros H C Hb M P Q x R HV.
  apply (touches K1 (kind e) (S n) _ _ (fun r => r) (fun K => (rev (gap_tail (b / 2) (List.tl K)) ++ behind w b, 0)) (gives e b 4 (S (S n)) V) V x);
    [|exact R|exact HV|]; revert H Q P; tables w b e; cbn [least]; intros Q P; cbn [plus] in Q; try specialize (Q eq_refl);
    try (destruct C as [C|C]; congruence); unfold behind; cbn [gap_tail Nat.div Nat.eqb Nat.divmod fst Nat.sub Nat.add].
  9-16: intros K; stack M; cbn [List.tl gap_tail]; facts.
  all: intros y K l m r; stack M; intros _ E; unfold cfgD; cbn [isV kT tipD tailOf kind List.tl fst snd].
  - touch 0 [] 2 [0; 0] (fun L l r => t1_mark 0 l _ r (Nat.le_0_l 1)).
  - touch 1 [] 1 [1; 0] (fun L l r => mark_even l _ r).
  - touch 1 [] 3 [0; 0] (fun L l r => t1_mark 1 l _ r (le_n 1)).
  - touch 0 [0; 0; 0; 0] 2 [0] (fun L l r => t1_Dd l _ r).
  - touch 1 [0; 0; 0; 1] 2 [0] (fun L l r => t1_Dd l _ r).
  - touch 0 [0; 0] 2 [0; 0] (fun L l r => t1_Db l _ r).
  - touch 1 [0; 1] 2 [0; 0] (fun L l r => t1_Db l _ r).
  - touch 1 [1] 2 [0; 0] (fun L l r => k12dv_contact l _ r).
Qed.
(* 3. The same for a register that keeps its last two digits l and 0 on the tape: they go into the digits of the word. *)
Definition top (K : list nat) := (List.hd 0 (List.tl K), rev (List.tl (List.tl K))).
Definition piece w := match w with Mark => VMark | Short => VDb | _ => VDd end.
(* The contact with the mark: the machine crosses the register, meets the mark behind g blanks and comes back with l and g in the new digits. *)
Lemma markV y K l0 n r g : 1 <= g <= 3 -> snd y <= 2 -> dsc [] (dig KV y) = DEnd (0 :: K) -> let '(l, U) := top (0 :: K) in
  cfgD KV y l0 n ([S0]^^g *> mk6 *> [S0]^^(vc g) *> r) -[tm]->+ cfgR l0 (3 + n) (enc (2 :: U ++ vdg l g)) (tc (vT g) *> r).
Proof.
  destruct y as [B lo]. intros Hg Hl E. destruct (vend B lo _ Hl E) as (l & Kc & Ks & EK & L1 & HS & HV). injection EK as ->. cbn [top List.hd List.tl].
  apply (touch_walk _ _ _ _ _ _ HS). eapply evstep_trans; [exact (vend_s _ _ _ _ _ _ HV)|].
  pose proof (low_mark l g (Kc ++ [1]) (base l0 (3 + n)) r L1 Hg) as W. rewrite rev_app_distr in W. exact W.
Qed.
(* A register of kind KV does the same at a word behind one to three blanks, in one contact; only the long word behind one blank needs two. *)
Lemma row_V w b e n V : reads KV w b = Some e -> b <> 0 -> w <> Long \/ b <> 1 -> b <= 3 -> (V mod 4 = 0)%Z -> (24 <= V)%Z ->
  Step true KV e b (vc b) (fun r => [S0]^^b *> cells w *> [S0]^^(vc b) *> r) (fun r => r) (S (S n)) V.
Proof.
  intros H B C Hb M P x R HV.
  apply (touches KV (kind e) (S n) _ _ (fun r => r)
    (fun K => let '(l, U) := top K in if b =? 1 then (U ++ [l + 2], 0) else (U ++ suffixV (piece w) l b, 2)) (gives e b (vc b) (S (S n)) V) V x);
    [|exact R|exact HV|].
  - intros y K l m r. stack M. intros Hy E. unfold cfgD. pose proof (markV y (c :: K) l m r b ltac:(lia) Hy E) as T.
    destruct y as [D lo]. destruct (vend D lo _ Hy E) as (l1 & Kc & Ks & EK & L1 & HS & HW). injection EK as -> ->.
    revert H T. tables w b e; intro T; try contradiction; try (destruct C; congruence); try exact T.
    all: first [refine (touchV VDd l1 Kc D lo Ks _ L1 _ HS HW l m r)|refine (touchV VDb l1 Kc D lo Ks _ L1 _ HS HW l m r)]; lia.
  - intros K. stack M. cbn [top List.hd List.tl]. revert H.
    tables w b e; try contradiction; try (destruct C; congruence); cbn [Nat.eqb piece suffixV vc]; facts.
Qed.
(* 4. Objects that take two or three contacts: a first one at one blank before a register of kind KV, and the last one of a frozen word *)
Ltac pows := rewrite ?Nat2Z.inj_succ, ?Z.pow_succ_r in * by lia.
(* A first contact at one blank: the last two digits l and 0 merge into the one digit l + 2, so the value is reflected. What stands behind
   the register afterwards, beh, is whatever the contact leaves. *)
Lemma one_blank n V x k' ob beh : k' = K1 \/ k' = KV ->
  (forall y l K c m r, snd y <= 2 -> dsc [] (dig KV y) = DEnd (0 :: l :: K) ->
    cfgD KV y c m (ob r) -[tm]->+ cfgD k' (rev K ++ [l + 2], 0) c (3 + m) (beh r)) ->
  Raw KV (S (S n)) x -> val KV x = V -> (V mod 4 = 0)%Z -> (12 <= V)%Z ->
  exists x', Raw k' (match k' with KV => S (S (S n)) | _ => S n end) x' /\
    (2 * val k' x' = match k' with KV => 4 * (2 * pow (S (S n)) + 6 - V) | _ => 2 * pow (S (S n)) + 4 - V end)%Z /\ Go true KV x ob k' x' beh.
Proof.
  intros C T R HV M P.
  apply (touches KV k' (S n) _ _ beh (fun K => let '(l, U) := top K in (U ++ [l + 2], 0))
    (fun v => 2 * v = match k' with KV => 4 * (2 * pow (S (S n)) + 6 - V) | _ => 2 * pow (S (S n)) + 4 - V end)%Z V); [|exact R|exact HV|].
  - intros y K l m r. stack M. exact (T y c K l m r).
  - intro K. stack M. cbn [top List.hd List.tl]. destruct C as [-> | ->]; facts.
Qed.
(* A register of kind KV one blank before the long word: the first contact changes the word to Dd1 and the register to kind K1, the second one,
   without any blank between them, takes the changed word as digits. *)
Lemma row_V_Long e n V : reads KV Long 1 = Some e -> (V mod 4 = 0)%Z -> (24 <= V)%Z ->
  Step true KV e 1 4 (fun r => [S0]^^1 *> Dd *> [S0]^^4 *> r) (fun r => r) (S (S n)) V.
Proof.
  intros H M P x R HV. apply Some_inj in H. subst e.
  destruct (one_blank n V x K1 (fun r => [S0]^^1 *> Dd *> [S0]^^4 *> r) (fun r => Dd1 *> [S0]^^4 *> r) (or_introl eq_refl)) as (x1 & R1 & V1 & G1);
    [|assumption|exact HV|exact M|lia|].
  { intros [B lo] l K c m r Hy E. destruct (vend B lo _ Hy E) as (l1 & Kc & Ks & EK & L1 & HS & HW). injection EK as -> ->.
    apply (touch_walk _ _ _ _ _ _ HS). eapply evstep_trans; [exact (vend_s _ _ _ _ _ _ HW)|].
    eapply evstep_trans; [exact (v_Dd1 l1 _ _ _ L1)|exact (push_run _ (l1 + 2) [] _ _ _)]. }
  destruct (touches K1 KE n (S n + 3) (fun r => Dd1 *> [S0]^^4 *> r) (fun r => r) (fun K => (rev K ++ [0; 2; 0], 0))
    (fun v => gives (Row KE false 1 (-28)) 1 4 (S (S n)) V v) (val K1 x1) x1) as (x2 & R2 & V2 & G2); [|exact R1|reflexivity| |].
  - intros y K l m r _ _ E. apply (touch_walk _ _ _ _ _ _ E). eapply evstep_trans; [apply t1_Dd1|]. pose proof (push_run (0 :: K) 2 [0] l (3 + m) (tc tE *> r)) as W. cbn [rev] in W. rewrite <- app_assoc in W. exact W.
  - intros K (A & S1 & S2 & _). pows. facts.
  - exists x2. split; [unfold size; cbn [turn more]; replace (S (S n) + 2 * 1) with (S n + 3) by lia; exact R2|].
    split; [exact V2|exact (go_trans _ _ _ _ _ _ _ _ _ _ G1 G2)].
Qed.
(* In a gap the register reads c blanks: its value falls by c and its length stays. *)
Lemma reads_down k n x c obj : Raw k (S n) x -> (Z.of_nat c <= val k x)%Z -> ((val k x - Z.of_nat c) mod 4 = 0)%Z ->
  exists y, Raw k (S n) y /\ (val k y = val k x - Z.of_nat c)%Z /\ Go false k x (fun r => [S0]^^c *> obj r) k y obj.
Proof.
  intros R C M. destruct (eats n c c _ (le_n _) (proj2 (proj2 R)) (proj1 (proj2 R)) C M) as (j & D & P & I & L & V).
  destruct (passes_go k _ x c j D R P) as (y & <- & Hy & G). exists y. unfold Raw. auto.
Qed.
(* A step of a register: it stands in front of an object and leaves another one behind it, with a gap in front that is g but for at most 9 blanks. *)
Definition StepD p (s : sst) (obj beh : side -> side) (g : nat) (s' : sst) := forall x G, Rep s x G -> exists x' G' j, Rep s' x' G' /\ g <= N.to_nat G' + 9 /\
  forall l n r, moves p (cfgS s x l n ([S0]^^(N.to_nat G) *> obj r)) (cfgS s' x' l (j + n) ([S0]^^(N.to_nat G') *> beh r)).
Lemma step_join p s o b g1 s1 c g s2 : StepD p s o b g1 s1 -> StepD false s1 b c g s2 -> StepD p s o c g s2.
Proof.
  intros A B x G R. destruct (A x G R) as (y & H & i & S & _ & P). destruct (B y H S) as (z & K & j & T & L & Q).
  exists z, K, (j + i). split; [exact T|]. split; [exact L|]. intros l n r. rewrite <- Nat.add_assoc. specialize (P l n r). specialize (Q l (i + n) r).
  destruct p; [exact (progress_evstep_trans _ _ _ _ P Q)|exact (evstep_trans _ _ _ _ P Q)].
Qed.
(* A step that leaves nothing works in front of every tape. *)
Lemma step_front p s o g s1 b : StepD p s o (fun r => r) g s1 -> StepD p s (fun r => o (b r)) b g s1.
Proof. intros A x G R. destruct (A x G R) as (y & H & i & S & L & P). exists y, H, i. split; [exact S|]. split; [exact L|]. intros. apply P. Qed.
(* THE LANDING: the gap down to the residue, the object, and at most one more reading of two blanks, until 4 divides the value again *)
Theorem land p k Hd q I e obj beh u g : hok Hd = true -> 1 <= q -> (turn e = true -> 2 <= q) -> u <= g -> u <= 6 ->
  let V := whole Hd q (I + Z.of_nat (bres I)) in (0 <= V)%Z ->
  2 + u <= g \/ turn e = false /\ 1 <= more e /\ ((plus e - p4 (more e) * Z.of_nat (bres I) - Z.of_nat u) mod 4 = 0)%Z ->
  Step p k e (bres I) u (fun r => [S0]^^(bres I) *> obj r) (fun r => [S0]^^(g - u) *> beh r) (2 * q + 1 + length Hd) V ->
  StepD p (k, Hd, q, I) obj beh g (next e (k, Hd, q, I) (Z.of_nat g)).
Proof.
  intros HH Q Q2 U U6 V V0 O ST x GN (_ & _ & M & R & HV). subst V. set (G := N.to_nat GN).
  replace (Z.of_N GN) with (Z.of_nat G) in * by lia. destruct (bres_spec I) as (d & E & B). set (b := bres I) in *.
  pose proof (four_pos q) as PP.
  assert (CH : Hd = [] \/ Hd = [0] \/ Hd = [1]) by exact (hok_cases Hd HH).
  assert (EH : length Hd <= 1) by (destruct CH as [->|[->| ->]]; cbn; lia). pose proof (pow_dig q _ EH) as PW. unfold whole in *. rewrite fourS in *.
  assert (N : exists n, 2 * q + 1 + length Hd = S n /\ exists m, size e (S n) = S m).
  { exists (2 * q + length Hd). split; [lia|]. unfold size.
    destruct (turn e); [exists (2 * q + length Hd + 2 * more e - 1)|exists (2 * q + length Hd + 2 * more e)]; lia. }
  destruct N as (n & N & m & N'). rewrite N in *.
  destruct (reads_down k n x (G - b) (fun r => [S0]^^b *> obj r) R ltac:(lia) ltac:(rewrite HV; lia)) as (y & RY & VY & G1).
  destruct (ST y RY ltac:(lia)) as (z & RZ & VZ & G2).
  assert (Z0 : (0 <= val (kind e) z)%Z) by (destruct (sums _ (proj2 (proj2 RZ))) as (S0' & _); unfold val, fs; lia).
  assert (C : exists c, c <= 3 /\ c <= g - u /\ (Z.of_nat c <= val (kind e) z)%Z /\ ((val (kind e) z - Z.of_nat c) mod 4 = 0)%Z).
  { destruct O as [O|(T & O1 & O)]; [exists (Z.to_nat (val (kind e) z mod 4)); unfold val in *; lia|]. exists 0.
    unfold gives in VZ. rewrite T in VZ. destruct (more e) as [|i]; [lia|]. rewrite fourS in *. lia. }
  destruct C as (c & C3 & C & CV & CM). rewrite N' in RZ.
  destruct (reads_down _ _ z c (fun r => [S0]^^(g - u - c) *> beh r) RZ CV CM) as (z' & RW & VW & G3).
  exists z', (N.of_nat (g - u - c)). rewrite Nat2N.id. rewrite <- N', <- N in RW.
  assert (RS : let '(_, Hd', q', I') := next e (k, Hd, q, I) (Z.of_nat g) in hok Hd' = true /\ 1 <= q' /\
    size e (2 * q + 1 + length Hd) = 2 * q' + 1 + length Hd' /\ val (kind e) z' = whole Hd' q' (I' + Z.of_nat (g - u - c))).
  { unfold next, zl, whole, gives, size in *. destruct (turn e); [specialize (Q2 eq_refl)|].
    - assert (P4 : (p4 (S (more e + q - 1)) = p4 (more e) * p4 q)%Z) by (rewrite <- p4plus; f_equal; lia). pose proof (p4plus (more e) q) as P5.
      clear - CH N Q2 PW VZ VW C M V0 P4 P5 U.
      destruct CH as [->|[->| ->]]; cbn [length] in *; try match goal with |- context[(?a <? 0)%Z] => destruct (a <? 0)%Z end; cbn [length];
        rewrite ?P4, ?fourS, ?P5; (split; [reflexivity|]); (split; [lia|]); (split; [lia|]); rewrite PW in VZ; lia.
    - split; [exact HH|]. split; [lia|]. split; [lia|]. rewrite fourS, p4plus. lia. }
  assert (GG : Go p k x (fun r => [S0]^^G *> obj r) (kind e) z' (fun r => [S0]^^(g - u - c) *> beh r)).
  { destruct G1 as [j1 G1], G2 as [j2 G2], G3 as [j3 G3]. exists (j3 + j2 + j1). intros l i r.
    replace G with ((G - b) + b) at 1 by lia. rewrite zeros_add. pose proof (G1 l i r) as Q1.
    pose proof (G2 l (3 * j1 + i) r) as Q2'. pose proof (G3 l (3 * j2 + (3 * j1 + i)) r) as Q3.
    cbv beta in Q1, Q2', Q3. rewrite <- zeros_add in Q3. replace (c + (g - u - c)) with (g - u) in Q3 by lia.
    replace (3 * (j3 + j2 + j1) + i) with (3 * j3 + (3 * j2 + (3 * j1 + i))) by lia.
    destruct p; [exact (evstep_progress_trans _ _ _ _ Q1 (progress_evstep_trans _ _ _ _ Q2' Q3))|exact
      (evstep_trans _ _ _ _ Q1 (evstep_trans _ _ _ _ Q2' Q3))]. }
  destruct (next e (k, Hd, q, I) (Z.of_nat g)) as [[[k' Hd'] q'] I'] eqn:EN.
  assert (k' = kind e) as -> by (unfold next in EN; destruct (turn e); [destruct Hd|]; congruence).
  destruct RS as (S1 & S2 & S3 & S4). rewrite S3 in RW. destruct GG as [j GG]. exists (3 * j). split; [|split; [lia|exact GG]].
  unfold Rep. rewrite nat_N_Z, <- S4, VW. auto.
Qed.
(* A step that uses u blanks behind the word leaves the other g - u blanks of a wider gap where they are. *)
Lemma with_gap p k e b u g w n V : u <= g -> Step p k e b u (fun r => [S0]^^b *> cells w *> [S0]^^u *> r) (fun r => r) n V ->
  Step p k e b u (fun r => [S0]^^b *> cells w *> [S0]^^g *> r) (fun r => [S0]^^(g - u) *> r) n V.
Proof.
  intros U H x R HV. destruct (H x R HV) as (y & S & P & j & G). exists y. split; [exact S|]. split; [exact P|]. exists j. intros.
  replace g with (u + (g - u)) at 1 by lia. rewrite zeros_add. apply G.
Qed.
(* THE TABLE. A register in front of any word: it reads its gap down to the residue b of I modulo 4, meets the word by one of the mechanisms above,
   and stands in the gap g behind the word as the next state, `next`, says. Nothing is asked of its digits. *)
Theorem read_raw k Hd q I w g e : let b := bres I in let V := whole Hd q (I + Z.of_nat b) in
  reads k w b = Some e -> hok Hd = true -> 1 <= q -> (turn e = true -> 2 <= q) -> (fee k w b <= Z.of_nat g)%Z -> (least k w b <= V)%Z -> (plus e = 28 -> V + 8 <= 4 * (Z.of_nat (length Hd) + 1) * p4 q)%Z ->
  StepD false (k, Hd, q, I) (fun r => cells w *> [S0]^^g *> r) (fun r => r) g (next e (k, Hd, q, I) (Z.of_nat g)).
Proof.
  intros b V H HH Q Q2 F Lo T. destruct (bres_spec I) as (d & E & B). fold b in E, B.
  assert (EH : length Hd <= 1) by (destruct (hok_cases Hd HH) as [->|[->| ->]]; cbn; lia). pose proof (pow_dig q _ EH) as PW.
  assert (M : (V mod 4 = 0)%Z) by (unfold V, whole; rewrite fourS; lia). pose proof (asks k w b B) as As.
  assert (N : exists n, 2 * q + 1 + length Hd = S (S n)) by (exists (2 * q - 1 + length Hd); lia). destruct N as [n N].
  assert (Z0 : exists u, (u <= g /\ u <= 6) /\
    (2 + u <= g \/ turn e = false /\ 1 <= more e /\ ((plus e - p4 (more e) * Z.of_nat b - Z.of_nat u) mod 4 = 0)%Z) /\
    Step false k e b u (fun r => [S0]^^b *> cells w *> [S0]^^u *> r) (fun r => r) (2 * q + 1 + length Hd) V).
  { rewrite N in *. clearbody b V. assert (D : (k = KE \/ w = Mark /\ b = 0) \/ k <> KE /\ (w <> Mark \/ b <> 0) /\ fee k w b = 6%Z).
    { destruct k; [auto| |]; destruct w, b as [|[|[|[|b]]]]; cbn [reads] in H; try discriminate H; try lia;
        first [left; solve [auto]|right; (split; [discriminate|]); (split; [|reflexivity]); first [left; discriminate|right; discriminate]]. }
    destruct D as [D|(D1 & D2 & D3)].
    - exists 0. split; [lia|]. split; [|apply (row_digits k w b e (S (S n)) V H D ltac:(lia)); destruct k, w; destruct D as [D|[D ->]]; first [discriminate D|cbn [least] in *; lia]].
      destruct (Z.eq_dec (fee k w b) 6) as [E6|E6]; [left; lia|right]. clear - H E6 B.
      destruct k, w; destruct b as [|[|[|[|b]]]]; cbn [reads fee] in *; try discriminate H; try lia; apply Some_inj in H; subst e; cbn [turn more plus];
        rewrite ?p4_1, ?p4_2, ?p4_3; repeat split; lia.
    - destruct k; [congruence| |].
      + exists 4. split; [lia|]. split; [left; lia|].
        exact (step_any _ _ _ _ _ _ _ _ _ (row_side w b e n V H D2 ltac:(lia) M Lo ltac:(intro A; specialize (T A); lia))).
      + assert (vc b <= 4) by (unfold vc; destruct b as [|[|?]]; lia). assert (L24 : (24 <= V)%Z) by (destruct w, b as [|b]; cbn [least] in Lo; solve [lia|destruct D2; contradiction]).
        assert (C : w = Long /\ b = 1 \/ (w <> Long \/ b <> 1)) by (destruct w, (Nat.eq_dec b 1); auto; right; left; discriminate).
        destruct C as [[-> ->]|C]; [exists 4|exists (vc b)]; (split; [lia|]); (split; [left; lia|]).
        * exact (step_any _ _ _ _ _ _ _ _ _ (row_V_Long e n V H M L24)).
        * exact (step_any _ _ _ _ _ _ _ _ _ (row_V w b e n V H ltac:(intros ->; destruct w; try discriminate H; destruct D2; congruence) C ltac:(lia) M L24)). }
  destruct Z0 as (u & (U & U6) & O & ST).
  exact (land false k Hd q I e _ (fun r => r) u g HH Q Q2 U U6 ltac:(fold b V; lia) O (with_gap _ _ _ _ _ _ _ _ _ U ST)).
Qed.
