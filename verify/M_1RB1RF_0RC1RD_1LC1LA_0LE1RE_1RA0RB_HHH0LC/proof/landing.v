(* A register takes a marker behind an odd gap (land), whatever its word: only what the gap leaves of its price counts.
   A register of P letters, price Y and an odd gap G leaves W = Y - G mod 4, and one of the digits it writes depends on W mod 16. If that is 12, the digit is a 2 that
   needs a value of 8 per letter (8 P + 1 <= W); otherwise any value of at least 0 is enough. This is `room`.
   A fresh register of P letters has price AP P + 2 - r in front of the gap r (landing). In one class of residues mod 4^(h+1) with h <= P, that W is large enough follows from
   the residue alone, since the least W allowed is smaller than the modulus (lin3e108_end.residue_lands). The first crossing and all later rows land this way; which row needs
   which bound stands at lin3e269_high.target_room. *)
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle e12_to_e12_place e17_to_e54_endl e35_to_e702_origin e54_to_e90_res one_fall lin3e90_inv
 e9_to_e16_pi r2_to_r6_sym r_to_t_count lin3d14_kappa lin3e17_word lin3c1_entry.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e82_word.
From Coq Require Import Bool Arith List NArith ZArith Lia.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3s7_blk lin3e15_psi lin3e17_word lin3e9_unit lin3e17_any
 lin3e82_word lin3e93_hd0.
Local Open Scope Z_scope.
Local Notation q4 n := (4 ^ Z.of_nat n).

Local Open Scope nat_scope.
(* A marker at 2j+1 blanks: the digits 2+j 0 0 stand behind the word of the next round. *)
Lemma contact_odd j X h : j <= 1 -> h <= 1 -> ~ In pBp X -> let '(w, c, _) := rndc (0 <? j) X in
  mcontact (enc (2 :: [h] ++ dg X ++ [0])) t1 (2 * j + 1) = Some (enc (addLast c [2; h] ++ dg w ++ [2 + j; 0; 0]), t1, 4).
Proof.
  intros Hj Hh NoB. pose proof (rndc_carry X NoB) as C. destruct (rndc false X) as [[w1 c1] e1] eqn:E1.
  change (enc (2 :: [h] ++ dg X ++ [0])) with (Tp :: T1 :: enc ([h] ++ dg X ++ [0])). unfold mcontact.
  rewrite (sweep_register [h] X _ _ _ ltac:(constructor; [exact Hh|constructor]) NoB E1).
  set (D := addLast c1 [1; h] ++ dg w1) in *. assert (ND : D <> []) by (unfold D; destruct c1; discriminate).
  destruct j as [|[|j]]; [| |lia]; cbn [Nat.ltb Nat.leb Nat.mul Nat.add mend].
  - rewrite E1, stk_snoc. change (0 + 2) with 2. cbv iota. rewrite walk_stk by (exact ND || reflexivity). unfold D. change (repeat Tp 2 ++ [T1; T0; T0]) with (Tp :: enc [2; 0; 0]). cbn [tl0 omap3].
    destruct c1; cbn [addLast rev app inc_head]; rewrite app_comm_cons, app_comm_cons, enc_app; reflexivity.
  - destruct (rndc true X) as [[w2 c2] e2]. destruct C as [_ C]. specialize (C [1; h]). fold D in C.
    destruct (exists_last ND) as [V [d EV]]. rewrite EV in *. rewrite !stk_snoc. rewrite addLast_snoc in C. change (0 + 2) with 2. cbv iota.
    replace (S (d + 2) :: stk V) with (stk (V ++ [S d])) by (rewrite stk_snoc; reflexivity). rewrite C.
    rewrite walk_stk by (destruct c2; discriminate || reflexivity).
    destruct c2; cbn [addLast rev app inc_head omap3 tl0 repeat]; change [Tp; Tp; T1; T0; T0] with (enc [3; 0; 0]); rewrite <- enc_app; reflexivity.
Qed.
(* What the round behind it does with the last letter: the digits F become G, with a carry b into the letters before, at the cost of u cells. *)
Definition Tail F b G u := forall X, X <> [] -> rest (stk X) (enc F) t1 = Some (enc (inc_head (addLast b X)) ++ enc G, t1, u).
Ltac tail_run := intros X HX; destruct (exists_last HX) as [V [d ->]]; rewrite stk_snoc; unfold rest; cbn [enc dt app repeat sweepE Nat.leb Nat.sub Nat.eqb].
Lemma walk_end V d E W : nz W = true -> walk (rev (map (fun x => x + 2) E) ++ d + 2 :: stk V) W = Some (enc (inc_head (V ++ [d])) ++ enc E ++ tl0 W).
Proof.
  intro N. replace (rev _ ++ d + 2 :: stk V) with (stk ((V ++ [d]) ++ E)) by (unfold stk; rewrite !map_app, !rev_app_distr; reflexivity).
  assert (P : V ++ [d] <> []) by (intro Q; apply app_eq_nil in Q; destruct Q; discriminate).
  rewrite walk_stk by (exact N || (intro Q; apply app_eq_nil in Q; destruct Q as [Q _]; exact (P Q))). rewrite inc_head_app, enc_app, <- app_assoc by exact P. reflexivity.
Qed.
(* The table for a letter x: what it becomes. *)
Definition leaves (x : ps) (j : nat) := match x with pB => [1; 0; j; 0; 0] | pD => [0; 0; j; 0; 0] | pC => [1; 1; j; 1; 0] | _ => [2; 1; j; 1; 0] end.
Definition takes (x : ps) := match x with pB | pD => 0 | _ => 4 end.
Lemma tail_odd x j : x <> pBp -> j <= 1 -> Tail (pdig x ++ [2 + j; 0; 0]) (match x with pDp => true | _ => false end) (leaves x j) (takes x).
Proof.
  intros Nx Hj X HX. destruct (exists_last HX) as [V [d ->]]. rewrite stk_snoc. unfold rest. clear HX.
  destruct j as [|[|j]]; [| |lia]; destruct x; try congruence; cbn [pdig app Nat.add leaves takes enc dt repeat sweepE Nat.leb Nat.sub Nat.eqb]; rewrite ?addLast_snoc;
    try match goal with |- context [endT (2 :: 2 :: ?K) t1] => change (endT (2 :: 2 :: K) t1) with (Some (3 :: K, [T1], t1, 4)) end; cbv beta iota.
  all: match goal with |- context [walk ?K ?W] => first
    [ rewrite (walk_end V d [1] W eq_refl : walk K W = _) | rewrite (walk_end V d [0] W eq_refl : walk K W = _)
    | rewrite (walk_end V d [1; 1; 0; 1] W eq_refl : walk K W = _) | rewrite (walk_end V d [1; 1; 1; 1] W eq_refl : walk K W = _)
    | rewrite (walk_end V d [2; 1; 0; 1] W eq_refl : walk K W = _) | rewrite (walk_end V d [2; 1; 1; 1] W eq_refl : walk K W = _)
    | rewrite (walk_end V (S d) [2; 1; 0; 1] W eq_refl : walk K W = _) | rewrite (walk_end V (S d) [2; 1; 1; 1] W eq_refl : walk K W = _) ] end; reflexivity.
Qed.
Lemma round_tail F b G u v h : ~ In pBp v -> Tail F b G u -> h <= 1 -> let '(v', c, _) := rndc b v in
  roundT (enc (2 :: [h] ++ dg v ++ F)) t1 = Some (enc (addLast c [2; h] ++ dg v' ++ G), t1, u).
Proof.
  intros NB HT Hh. rewrite roundT_head by (constructor; [exact Hh|constructor]). rewrite enc_app.
  rewrite (rest_prefix v _ t1 b (enc G) t1 u (fun _ X HX => HT X HX)) by discriminate.
  destruct (rndc b v) as [[v' c] e] eqn:E. destruct (rndc_law v b v' c e NB E) as (_ & -> & _).
  rewrite (app_assoc (addLast c [2; h])), (enc_app _ G). destruct c; reflexivity.
Qed.
(* A mark turns the round before it reaches the digits F behind the word. *)
Lemma round_mark F v h : In pBp v -> h <= 1 -> let '(v', c, _) := rnd v in roundT (enc (2 :: [h] ++ dg v ++ F)) t1 = Some (enc (addLast c [2; h] ++ dg v' ++ F), t1, 0).
Proof.
  intros B Hh. rewrite roundT_head by (constructor; [exact Hh|constructor]). rewrite enc_app.
  rewrite (rest_prefix v _ t1 true [] t1 0 (fun N => False_ind _ (N B))) by discriminate. fold (rnd v).
  destruct (rnd v) as [[v' c] e] eqn:E. destruct (rnd_law _ _ _ _ E) as (_ & _ & [(_ & N & _)|(-> & _)]); [exfalso; exact (N B)|].
  rewrite (app_assoc (addLast c [2; h])), (enc_app _ F). destruct c; reflexivity.
Qed.
Local Open Scope Z_scope.
(* The head digit pays the carry that leaves a word of value at least 0. *)
Lemma head_pays v M hb c (V : Z) : length v = M -> Ew v = V + b2z c * q4 (S M) -> 0 <= V + bank hb M ->
  exists h, addLast c [2; hdd hb]%nat = [2; hdd h]%nat /\ Ew v + bank h M = V + bank hb M.
Proof.
  intros L E P. pose proof (Ew_ub v) as U. rewrite L in U. destruct c.
  - destruct hb; [|exfalso; cbn [bank b2z] in *; lia]. exists false. split; [reflexivity|]. cbn [bank b2z] in *. lia.
  - exists hb. split; [reflexivity|]. cbn [b2z] in E. lia.
Qed.
(* However many marks stand in the word, the rounds take them away and keep its value. They use no cell. *)
Lemma unmarked F m : forall w hb, (nfrz w < N.of_nat m)%N -> 0 <= Ew w + bank hb (length w) ->
  exists k hb' w', length w' = length w /\ ~ In pBp w' /\ Ew w' + bank hb' (length w) = Ew w + bank hb (length w) /\
    forall l n r, cfgR l n (enc (2 :: [hdd hb] ++ dg w ++ F)%nat) (tc t1 *> r) -[tm]->* cfgR l (3 * k + n) (enc (2 :: [hdd hb'] ++ dg w' ++ F)%nat) (tc t1 *> r).
Proof.
  induction m as [|m IH]; intros w hb Fr V; [lia|]. destruct (in_dec ps_eq_dec pBp w) as [B|NB].
  2: { exists 0%nat, hb, w. split; [reflexivity|]. split; [exact NB|]. split; [reflexivity|]. intros. apply evstep_refl. }
  pose proof (round_mark F w (hdd hb) B ltac:(destruct hb; cbn; lia)) as R. destruct (rnd w) as [[v c] e] eqn:E.
  destruct (rnd_law _ _ _ _ E) as (L & EV & [(_ & NB & _)|(-> & Dn & _)]); [exfalso; exact (NB B)|]. cbn [b2z] in EV.
  destruct (head_pays v (length w) hb c (Ew w) L ltac:(rewrite EV; unfold q4; lia) V) as (h1 & EH & V1). rewrite EH in R.
  destruct (IH v h1 ltac:(lia) ltac:(rewrite L; lia)) as (k & h2 & v2 & L2 & N2 & V2 & R2). rewrite L in *.
  exists (S k), h2, v2. split; [exact L2|]. split; [exact N2|]. split; [lia|]. intros l n r.
  eapply evstep_trans; [apply progress_evstep; exact (roundT_sound _ _ _ _ _ l n r R)|].
  replace (3 * S k + n)%nat with (3 * k + (3 + n))%nat by lia. apply R2.
Qed.
Definition carries (x : ps) := match x with pDp => true | _ => false end.
(* The contact at 2j+1 blanks and the rounds behind it: they leave a last letter x, and x decides the digits. *)
Lemma touch_odd j M X h : (j <= 1)%nat -> length X = S M -> ~ In pBp X -> let V := Ew X + bank h (S M) - 4 * Z.of_nat j in 0 <= V ->
  exists x v h2 (e : nat), x <> pBp /\ length v = M /\ 4 * (Ew v + bank h2 M) = V - 4 * edg x - 16 * b2z (carries x) /\
    forall l n r, cfgR l n (reg h X) (tc t1 *> [S0]^^(2 * j + 1) *> mk6 *> [S0]^^(4 + takes x) *> r) -[tm]->* cfgR l (e + n) (enc (2 :: [hdd h2] ++ dg v ++ leaves x j)%nat) (tc t1 *> r).
Proof.
  intros Hj LX NoB V V0. pose proof (contact_odd j X (hdd h) Hj ltac:(destruct h; cbn; lia) NoB) as C. destruct (rndc (0 <? j)%nat X) as [[w c] e] eqn:R.
  destruct (rndc_law _ _ w c e NoB R) as (Lw & _ & Vw & _). rewrite LX in *.
  destruct (head_pays w (S M) h c (Ew X - 4 * Z.of_nat j) Lw ltac:(rewrite Vw; unfold q4; destruct j as [|[|j]]; [| |lia]; cbn [Nat.ltb Nat.leb b2z]; lia) ltac:(unfold V in V0; lia)) as (h1 & EH & V1). rewrite EH in C.
  destruct (unmarked [2 + j; 0; 0]%nat (S (N.to_nat (nfrz w))) w h1 ltac:(lia) ltac:(rewrite Lw; lia)) as (k & h3 & z & Lz & Nz & Vz & R2). rewrite Lw in *.
  assert (NW : z <> []) by (intros ->; discriminate Lz). destruct (exists_last NW) as [v [x ->]]. clear NW. rewrite length_app in Lz. cbn [length] in Lz. assert (Lv : length v = M) by lia.
  assert (Nx : x <> pBp) by (intros ->; apply Nz, in_or_app; right; left; reflexivity). assert (Nv : ~ In pBp v) by (intro B; apply Nz, in_or_app; left; exact B).
  rewrite Ew_app in Vz. cbn [Ew length] in Vz. change (q4 1) with 4 in Vz. change (q4 0) with 1 in Vz.
  assert (Bk : bank h3 (S M) = 4 * bank h3 M) by (destruct h3; [exact (q4S (S M))|reflexivity]).
  assert (B4 : exists b, bank h3 M = 4 * b) by (destruct h3; [exists (q4 M); exact (q4S M)|exists 0; reflexivity]). destruct B4 as [b B4].
  destruct (lin3c1_entry.Ew_mod4 v) as [a E4].
  pose proof (round_tail _ _ _ _ v (hdd h3) Nv (tail_odd x j Nx Hj) ltac:(destruct h3; cbn; lia)) as R3. fold (carries x) in R3. destruct (rndc (carries x) v) as [[v' c'] e'] eqn:E'.
  destruct (rndc_law _ _ v' c' e' Nv E') as (Lv' & _ & Vv' & _). rewrite Lv in *.
  destruct (head_pays v' M h3 c' (Ew v - 4 * b2z (carries x)) Lv' ltac:(rewrite Vv'; unfold q4; lia) ltac:(unfold V in V0; destruct x; cbn [carries edg b2z] in *; lia)) as (h4 & EH4 & V4). rewrite EH4 in R3.
  exists x, v', h4, (3 + (3 * k + 3))%nat. split; [exact Nx|]. split; [exact Lv'|]. split; [unfold V; lia|]. intros l n r. rewrite (lin3b1_jump.zeros_add 4).
  eapply evstep_trans; [apply progress_evstep; exact (mcontact_sound _ _ _ _ _ _ l n ([S0]^^(takes x) *> r) C)|].
  eapply evstep_trans; [exact (R2 l (3 + n)%nat _)|]. rewrite dg_app, <- !app_assoc.
  replace (dg [x]) with (pdig x) by (cbn [dg]; rewrite app_nil_r; reflexivity).
  replace (3 + (3 * k + 3) + n)%nat with (3 + (3 * k + (3 + n)))%nat by lia. apply progress_evstep. exact (roundT_sound _ _ _ _ _ l _ r R3).
Qed.
(* The digits become a register again. Behind B, C and D stands a word, which needs no more than a value of at least 0. Behind A and D' stands a digit 2, and turning it needs 8 per letter. *)
Definition room P (W : Z) := 0 <= W /\ (W mod 16 = 12 -> 8 * Z.of_nat P + 1 <= W <= 8 * q4 P - 20).
Lemma close_odd j M x v h W : (j <= 1)%nat -> (1 <= M)%nat -> x <> pBp -> length v = M -> 4 * (Ew v + bank h M) = W - 4 * edg x - 16 * b2z (carries x) -> room (S M) W ->
  exists w h' k c, okG w /\ length w = S (S M) /\ Ew w + bank h' (S (S M)) + Z.of_nat (4 + takes x + c) = 4 * W + 24 + 8 * Z.of_nat j /\ (c <= 32 * M + 48)%nat /\
    forall l n r, cfgR l n (enc (2 :: [hdd h] ++ dg v ++ leaves x j)%nat) (tc t1 *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (reg h' w) (tc t1 *> r).
Proof.
  intros Hj M1 Nx L E [R0 R1].
  assert (S : (exists a b, leaves x j = (dg [a; b] ++ [0])%nat /\ 16 * edg a + 4 * edg b + Z.of_nat (takes x) = 20 + 8 * Z.of_nat j + 16 * edg x /\ carries x = false) \/
    leaves x j = [2; 1; j; 1; 0]%nat /\ takes x = 4%nat /\ 4 * edg x + 16 * b2z (carries x) = 12).
  { destruct j as [|[|j]]; [| |lia]; destruct x; try congruence; cbn [leaves takes carries]; try (right; repeat split; reflexivity); left.
    - exists pA, pC. repeat split.
    - exists pB, pD. repeat split.
    - exists pC, pC. repeat split.
    - exists pA, pA. repeat split.
    - exists pB, pB. repeat split.
    - exists pC, pA. repeat split. }
  destruct S as [(a & b & -> & Eab & Cx)|(-> & -> & Ex)].
  - rewrite Cx in E. cbn [b2z] in E.
    assert (EY : Ew (v ++ [a; b]) + bank h (S (S M)) + Z.of_nat (takes x) = 4 * W + 20 + 8 * Z.of_nat j).
    { rewrite Ew_app. cbn [Ew length]. change (q4 2) with 16. change (q4 1) with 4. change (q4 0) with 1.
      assert (bank h (S (S M)) = 16 * bank h M) by (destruct h; cbn [bank]; [rewrite !q4S; ring|reflexivity]). lia. }
    assert (LY : length (v ++ [a; b]) = S (S M)) by (rewrite length_app, L; cbn [length]; lia).
    assert (U : (takes x <= 4)%nat) by (destruct x; cbn; lia).
    destruct (tailnorm false t1 (hdd h) (v ++ [a; b]) (Forall_inv (lin3e17_word.hdd_le h)) ltac:(right; reflexivity) ltac:(intro Q; rewrite Q in LY; discriminate)) as (h' & w & k & c & Hh & KW & LW & VW & CW & R).
    { destruct h; cbn [hdd bank] in *; [discriminate|]. intros _. destruct x; try congruence; cbn [edg takes] in *; lia. }
    rewrite LY, bank_4 in *. destruct (digit_hdd h' Hh) as (y & ->). rewrite bank_4 in VW. exists w, y, k, c.
    split; [exact KW|]. split; [exact LW|]. split; [lia|]. split; [lia|]. intros l n r. specialize (R l n r). unfold rin, tin, regP in R. rewrite dg_app, <- app_assoc in R. exact R.
  - set (D := ([hdd h] ++ dg v ++ [2; 1; j; 1; 0])%nat).
    assert (Hd1 : (hdd h <= 1)%nat) by (destruct h; cbn; lia).
    destruct (lin3e90_run.stD_dg v (Z.of_nat (hdd h)) (1 - Z.of_nat (hdd h))) as [S1 S2]. pose proof (Ew_ub v) as Ub.
    pose proof (lin3e90_pair.AD_dg v (Z.of_nat (hdd h)) (1 - Z.of_nat (hdd h))) as Ad.
    pose proof (lin3e90_pair.ds_dg v) as Pt. rewrite L in *.
    assert (Q4 : q4 (S M) = 4 * 4 ^ Z.of_nat M) by exact (q4S M). pose proof (bank_4 M h) as Bk. rewrite Q4 in *.
    destruct (lin3c1_entry.Ew_mod4 v) as [a E4]. assert (W16 : W mod 16 = 12) by (destruct h; cbn [bank] in *; rewrite ?Q4 in *; lia). specialize (R1 W16).
    assert (F : 2 * fs D = 4 * W + 16 + 8 * Z.of_nat j /\ Inv D).
    { assert (St : lin3e90_inv.step (0, 0) (hdd h) = (Z.of_nat (hdd h), 1 - Z.of_nat (hdd h))) by (unfold lin3e90_inv.step; cbn [fst snd]; f_equal; lia).
      unfold fs, fin, Inv, D. cbn [app stD AD]. rewrite St.
      rewrite stD_app, AD_app. destruct (stD _ (dg v)) as [s t]. cbn [fst snd] in S1, S2.
      cbn [stD AD]. unfold lin3e90_inv.step, hf. cbn [fst snd Nat.div2 Z.of_nat]. replace (Nat.div2 j) with 0%nat by (destruct j as [|[|j]]; [reflexivity|reflexivity|lia]).
      split; [lia|]. split; [destruct h; cbn; lia|]. split; [apply Ad; lia|]. repeat split; lia. }
    destruct F as [F I0].
    destruct (lin3e93_hd0.finish2c t1 D (5 * M + 4) (S (S M)) ltac:(right; reflexivity) I0) as (h' & w & k & c & Hh & KW & LW & VW & CW & R).
    { apply lin3e90_inv.within_len. unfold D. rewrite !lin3e90_inv.ds_app, !length_app, lin3d14_kappa.dg_len', L. cbn [length lin3e90_inv.ds]. lia. }
    { unfold D. rewrite !length_app, lin3d14_kappa.dg_len', L. cbn [length]. lia. }
    { lia. }
    { lia. }
    destruct (digit_hdd h' Hh) as (y & ->). pose proof (bank_4 (S (S M)) y) as Bb. rewrite q4S in Bb. exists w, y, k, c.
    split; [exact KW|]. split; [exact LW|]. split; [unfold q4 in *; lia|]. split; [lia|]. intros l n r. exact (R l n r).
Qed.
(* The landing. A register of M+1 letters and price Y meets a marker behind an odd gap G. The gap takes the marks out of its word, and what is left of the price
   when the gap is used up decides the rest: it gains one letter, and its new price is 4Y + 22 - H. *)
Theorem land M hb w (G H : N) Y : (1 <= M)%nat -> length w = S M -> Ew w + bank hb (S M) - Z.of_N G + 2 = Y -> N.odd G = true -> let W := Y - Z.of_N (G mod 4) in
  room (S M) W -> 32 * Z.of_nat M + 62 <= Z.of_N H -> exists w' hb' G', Reg (S (S M)) hb' w' G' (4 * Y + 22 - Z.of_N H) /\ (G' <= H <= G' + 32 * N.of_nat M + 56)%N /\ Cross t1 H hb w G hb' w' G'.
Proof.
  intros M1 L EY Od W Rm HH.
  assert (exists m j, (j <= 1)%nat /\ N.to_nat G = (4 * m + (2 * j + 1))%nat /\ W = Ew w + bank hb (S M) - 4 * Z.of_nat m - 4 * Z.of_nat j) as (m & j & Hj & EG & EW).
  { apply N.odd_spec in Od. destruct Od as [q Q]. pose proof (N.div_mod G 4 ltac:(lia)) as D. exists (N.to_nat (G / 4)), (N.to_nat (G mod 4 / 2)).
    assert (O4 : (G mod 4 = 1 \/ G mod 4 = 3)%N) by lia. unfold W. destruct O4 as [O4|O4]; rewrite O4 in *; [change (1 / 2)%N with 0%N|change (3 / 2)%N with 1%N]; split; [lia|split; lia|lia|split; lia]. }
  clearbody W. pose proof (proj1 Rm) as W0.
  destruct (unmark t1 (S M) hb w m ltac:(right; reflexivity) ltac:(lia) L ltac:(cbv zeta; lia)) as (X & h & k & LX & NoB & EX & _ & R1).
  destruct (touch_odd j M X h Hj LX NoB ltac:(lia)) as (x & v & h2 & e & Nx & Lv & E2 & R2). replace (Ew X + bank h (S M) - 4 * Z.of_nat j) with W in E2 by lia.
  destruct (close_odd j M x v h2 W Hj M1 Nx Lv E2 Rm) as (z & h3 & k3 & c & KW & LW & VW & CW & R3).
  assert (U : (takes x <= 4)%nat) by (destruct x; cbn; lia).
  exists z, h3, (H - N.of_nat (4 + takes x + c))%N. split; [split; [exact KW|]; split; [exact LW|]; split; [lia|lia]|]. split; [lia|].
  exists (3 * k3 + e + 3 * k)%nat. intros n l r. rewrite EG, (zeros_add (4 * m)). eapply evstep_trans; [exact (R1 l n _)|].
  replace (N.to_nat H) with ((4 + takes x) + (c + N.to_nat (H - N.of_nat (4 + takes x + c))))%nat by lia. rewrite (zeros_add (4 + takes x)), (zeros_add c).
  eapply evstep_trans; [exact (R2 l _ _)|].
  replace (3 * k3 + e + 3 * k + n)%nat with (3 * k3 + (e + (3 * k + n)))%nat by lia. exact (R3 l _ _).
Qed.
Import lin3e9_unit lin3e9_inv lin3e27_merge lin3e702_origin lin3e16_turn lin3r20_round lin3r20_jumpc lin3e35_hcr.
(* A fresh register of P letters lands at the gap r. *)
Definition Lands P (r : Z) := 6 <= r /\ r mod 2 = 1 /\ room P (AP P + 2 - r - r mod 4).
Lemma fresh_price P : (1 <= P)%nat -> Ew (wFresh P) + bank true P = AP P.
Proof.
  intro HP. destruct (fresh_word P HP) as (_ & K & _ & L & I & _). pose proof (stOf_psi_G P true _ K L) as V. pose proof (LpN_ge5 P HP).
  rewrite I in V. replace (stOf P true (LpN P - 3)) with (scN P) in V by (unfold stOf, offR, scN; cbn [isOdd levF regN N.eqb Pos.eqb]; lia).
  unfold AP, psiC. rewrite V. cbn [regN]. rewrite Kc_reg, N2Z.inj_pow, nat_N_Z. cbn [bank]. change (Z.of_N 4) with 4. lia.
Qed.
(* A gap of six words is wide enough for a landing. *)
Lemma six_wide P : (2 <= P)%nat -> (32 * N.of_nat P + 62 <= 6 * LpN P)%N.
Proof. intro H. destruct P as [|P]; [lia|]. rewrite LpN_S. pose proof (lin3e35_kap.LpN_lin P). lia. Qed.
(* The fresh register of size P, r blanks in front of a marker with the gap H behind it, takes the marker. *)
Definition meets P (H r : N) := exists a b G, contactOver P H (Z.of_N r) G a b /\
  forall l rr, cfgR l 2 (enc (phiO P (2 * Lp P - 2))) (tc t1 *> [S0]^^(N.to_nat r) *> mk6 *> [S0]^^(N.to_nat H) *> rr) -[tm]->*
    cfgR l (N.to_nat b) (enc (phiO (S P) (N.to_nat a))) (tc t1 *> [S0]^^(N.to_nat G) *> rr).
Theorem landing P (r H : N) : (2 <= P)%nat -> Lands P (Z.of_N r) -> 32 * Z.of_nat P + 30 <= Z.of_N H -> meets P H r.
Proof.
  intros HP (R6 & Od & Rm) HH. destruct (fresh_word P ltac:(lia)) as (A & K & _ & L & _ & J). pose proof (fresh_price P ltac:(lia)) as Y. pose proof (pow4_L P) as F. set (w := wFresh P) in *.
  destruct P as [|M]; [lia|].
  destruct (land M true w r H (AP (S M) + 2 - Z.of_N r) ltac:(lia)) as (w' & hb' & G' & (K' & L' & G6 & Y') & Ge & e & Go).
  { exact L. }
  { lia. }
  { apply N.odd_spec. exists (r / 2)%N. rewrite <- (N2Z.id (2 * _ + 1)), <- (N2Z.id r) at 1. f_equal. lia. }
  { cbv zeta. replace (AP (S M) + 2 - Z.of_N r - Z.of_N (r mod 4)) with (AP (S M) + 2 - Z.of_N r - Z.of_N r mod 4) by lia. exact Rm. }
  { lia. }
  pose proof (entry_price _ hb' w' K' L') as E. pose proof (tally t1 H true w r hb' w' G' 2 (e + 2) ltac:(rewrite L', L; reflexivity) (Go 2%nat)) as C.
  pose proof (idx3 w' (okG_fex _ K')) as J'. rewrite L' in J'. pose proof (origin_shift (S M)) as O. pose proof (pow4_L (S (S M))) as F'.
  destruct (reg_phi _ hb' w' K' L') as [A' _]. rewrite (proj1 (phiFN_O _ _)) in A'.
  pose proof (KR_KU (S M) ltac:(lia)) as EK. unfold KU, scN in EK.
  assert (Of : Z.of_N (stOf (S (S M)) hb' (idx w')) = Z.of_N (idx w') + (if hb' then Z.of_N (LpN (S (S M))) + 1 else 1)) by (unfold stOf, offR; destruct hb'; cbn [isOdd levF regN N.eqb Pos.eqb]; lia).
  destruct (okG_blk w' K') as (_ & Lt & _). rewrite L' in Lt.
  exists (stOf (S (S M)) hb' (idx w')), (N.of_nat (e + 2)), G'.
  split; [split; [destruct hb'; lia|]; split; [lia|]; split|].
  { pose proof (psi_t1 (S (S M)) 0) as Z0. unfold KR. unfold Cw in E, O. destruct hb'; cbn [bank regN] in *; lia. }
  { rewrite EK. destruct hb'; cbn [bank hdd] in *; lia. }
  intros l rr. rewrite A, A', Nat2N.id. exact (Go 2%nat l rr).
Qed.
(* The register s in front of any gap G first drops to the fresh one, with the rest r of the gap. *)
Theorem meets_from P (H r s n G : N) : (1 <= P)%nat -> meets P H r -> (s <= 2 * LpN (S P))%N -> (bOf (S P) s + r = G)%N -> exists a b G', contactOver P H (Z.of_N r) G' a b /\
  forall l rr, cfgR l (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat H) *> rr) -[tm]->*
    cfgR (ls l [2; 6 + 3 * N.to_nat s + N.to_nat n]%nat) (N.to_nat b) (enc (phiO (S P) (N.to_nat a))) (tc t1 *> [S0]^^(N.to_nat G') *> rr).
Proof.
  intros HP (a & b & G' & C & Run) Hs E. exists a, b, G'. split; [exact C|]. intros l rr.
  eapply evstep_trans; [exact (lin3e12_place.level_run P t1 s G l (N.to_nat n) _ HP (or_intror eq_refl) Hs ltac:(lia))|]. replace (G - bOf (S P) s)%N with r by lia. exact (Run _ rr).
Qed.
