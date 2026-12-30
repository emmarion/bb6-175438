(* 13 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c2_to_c9_glue d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e15_to_e17_bval e1b_to_e1b_sim8 e9_to_e16_pi
 m3_to_s6_dd r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e17_any.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d25_train lin3s7_blk lin3s7_cells lin3e9_unit lin3e15_psi lin3e17_word
 lin3e17_abs lin3e17_law.
Local Open Scope Z_scope.
Definition edg (x : ps) : Z :=
  match x with lin3k_phi.pA => 3 | pB => 2 | pBp => 1 | pC => 1 | pD => 0 | pDp => -1 end.
Fixpoint Ew (w : list ps) : Z :=
  match w with [] => 0 | x :: v => edg x * 4 ^ Z.of_nat (S (length v)) + Ew v end.
Definition b2z (b : bool) : Z := if b then 1 else 0.
Definition b2n (b : bool) : N := if b then 1%N else 0%N.
Lemma p4S k : 4 ^ Z.of_nat (S k) = 4 * 4 ^ Z.of_nat k.
Proof. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. Qed.
Lemma p4pos k : 0 < 4 ^ Z.of_nat k.
Proof. apply Z.pow_pos_nonneg; lia. Qed.
Lemma Ew_app u v : Ew (u ++ v) = 4 ^ Z.of_nat (length v) * Ew u + Ew v.
Proof.
  induction u as [|x u IH]; [cbn [app Ew]; lia|]. cbn [app Ew]. rewrite IH, length_app.
  rewrite !p4S, Nat2Z.inj_add, Z.pow_add_r by lia. ring.
Qed.
Lemma Ew_ub w : Ew w <= 4 ^ Z.of_nat (S (length w)) - 4.
Proof.
  induction w as [|x v IH]; [cbn; lia|]. cbn [Ew length]. rewrite (p4S (S (length v))).
  pose proof (p4pos (S (length v))). destruct x; cbn [edg]; lia.
Qed.
Lemma Ew_Dp v : Ew (pDp :: v) < 0.
Proof. cbn [Ew edg]. pose proof (Ew_ub v). pose proof (p4pos (S (length v))). lia. Qed.
Theorem Ew_Ev w : Ev w = Ew w.
Proof.
  unfold Ev. induction w as [|x v IH]; [reflexivity|].
  cbn [Tv nfrz fex Ew]. rewrite <- IH.
  pose proof (pow4_Lp (length v)) as EL. apply (f_equal Z.of_N) in EL.
  rewrite N2Z.inj_pow, nat_N_Z in EL. change (Z.of_N 4) with 4 in EL.
  pose proof (LpN_pos (length v)) as HL.
  rewrite !N2Z.inj_add, N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. change (Z.of_N 4) with 4.
  destruct x; cbn [nfz tdg edg]; rewrite ?N2Z.inj_sub by lia; lia.
Qed.
Lemma rndc_law w : forall cin w' cout e, ~ In pBp w -> rndc cin w = (w', cout, e) ->
  length w' = length w /\ e = true /\
  Ew w' = Ew w - 4 * b2z cin + b2z cout * 4 ^ Z.of_nat (S (length w)) /\
  (nfrz w' + b2n cout <= nfrz w + b2n cin)%N /\ (cellsW w' + b2n cout = cellsW w + b2n cin)%N.
Proof.
  induction w as [|x v IH]; intros cin w' cout e Hb H.
  - cbn in H. injection H as <- <- <-. destruct cin; cbn; repeat split; lia.
  - assert (Hb' : ~ In pBp v) by (intro; apply Hb; right; assumption).
    assert (Hx : x <> pBp) by (intro; apply Hb; left; congruence).
    destruct (rndc cin v) as [[v2 c] e0] eqn:E.
    destruct (IH cin v2 c e0 Hb' E) as (L & Ee & EE & EF & EC).
    rewrite rndc_cons, E in H by exact Hx. injection H as <- <- <-.
    cbn [length Ew nfrz cellsW]. rewrite L, EE. rewrite (p4S (S (length v))).
    set (p := 4 ^ Z.of_nat (S (length v))) in *.
    split; [reflexivity|]. split; [exact Ee|].
    destruct x; try congruence; destruct c; destruct cin; cbn [pre pinc cy edg b2z b2n nfz ccl] in *;
      (split; [(clear - p;lia)|split; (clear - EC EF;lia)]).
Qed.
Theorem rnd_law w w' c e : rnd w = (w', c, e) ->
  length w' = length w /\ Ew w' = Ew w - 4 * b2z e + b2z c * 4 ^ Z.of_nat (S (length w)) /\
  ((e = true /\ ~ In pBp w /\ (cellsW w' + b2n c = cellsW w + 1)%N) \/
   (e = false /\ (nfrz w' + b2n c < nfrz w)%N /\ (cellsW w' + 3 + b2n c = cellsW w)%N)).
Proof.
  intro H. destruct (bfree_or_split w) as [Hb | (u & v & -> & Hu)].
  - destruct (rndc_law w true w' c e Hb H) as (L & -> & EE & EF & EC).
    split; [exact L|]. split; [cbn [b2z] in *; lia|]. left. cbn [b2n] in EC. auto.
  - unfold rnd in H. rewrite rndc_split in H by exact Hu.
    destruct (rndc false u) as [[u1 c1] e1] eqn:E. injection H as <- <- <-.
    destruct (rndc_law u false u1 c1 e1 Hu E) as (L & _ & EE & EF & EC).
    rewrite !length_app. cbn [length]. rewrite L. split; [reflexivity|].
    rewrite !Ew_app. cbn [Ew edg length b2z] in *. rewrite EE.
    split.
    + replace (S (length u + S (length v))) with (S (length u) + S (length v))%nat by lia.
      rewrite (Nat2Z.inj_add (S (length u))), Z.pow_add_r by lia. ring.
    + right. split; [reflexivity|]. rewrite !nfrz_app, !cellsW_app. cbn [nfrz cellsW nfz ccl b2n] in *. lia.
Qed.
Lemma carry_top w w' e : rnd w = (w', true, e) -> w = [] \/ exists v, w = pDp :: v.
Proof.
  destruct w as [|x v]; [auto|]. intro H. right. unfold rnd in H.
  destruct x; cbn [rndc] in H; try (destruct (rndc true v) as [[v2 c] e0]);
    apply (f_equal (fun t => snd (fst t))) in H; cbn [fst snd cy] in H; try discriminate. eexists. reflexivity.
Qed.
Lemma no_carry w w' c e : w <> [] -> 0 <= Ew w -> rnd w = (w', c, e) -> c = false.
Proof.
  intros Hne H0 H. destruct c; [|reflexivity]. destruct (carry_top w w' e H) as [->|[v ->]]; [congruence|].
  pose proof (Ew_Dp v). lia.
Qed.
Section Any.
Variable U : list nat.
Hypothesis HU : Forall (fun x => (x <= 1)%nat) U.
Definition regU (w : list ps) : list rt := enc ((2 :: U) ++ dg w ++ [0])%nat.
Lemma ne_len (w w' : list ps) : w <> [] -> length w' = length w -> w' <> [].
Proof. intros H L E. subst w'. destruct w; [congruence|discriminate]. Qed.
(* A contact at two blanks uses four more blanks. Its result is
   independent of both tape continuations and the incoming counter. *)
Lemma wcont_any X : X <> [] -> ~ In pBp X -> 0 <= Ew X ->
  exists Z, length Z = S (length X) /\ Ew Z = 4 * Ew X - 8 /\ (cellsW Z = cellsW X + 3)%N /\
    forall l n r, cfgR l n (regU X) (tc t1 *> [S0]^^2 *> mk6 *> [S0]^^4 *> r) -[tm]->+
                    cfgR l (3 + n) (regU Z) (tc t1 *> r).
Proof.
  intros Hne Hb H0. destruct (rnd (X ++ [pDp])) as [[Z c] e] eqn:E.
  assert (Ec : c = false).
  { destruct c; [|reflexivity]. destruct (carry_top _ _ _ E) as [E0|[v E0]].
    - destruct X; discriminate.
    - destruct X as [|x X]; [congruence|]. cbn [app] in E0. injection E0 as -> _. pose proof (Ew_Dp X). lia. }
  subst c.
  destruct (rnd_law _ _ _ _ E) as (L & EE & [(-> & _ & EC) | (-> & _ & _)]).
  - exists Z. rewrite length_app in L. cbn [length] in L. split; [lia|].
    rewrite Ew_app in EE. cbn [Ew edg length b2z] in EE. change (4 ^ Z.of_nat 1) with 4 in EE.
    split; [lia|]. rewrite cellsW_app in EC. cbn [cellsW ccl b2n] in EC. split; [lia|].
    intros l n r. exact (wcontact U X l n r HU Hb Z false true E).
  - exfalso. destruct (rndc_law _ true Z false false (noBp_snoc X Hb) E) as (_ & Hf & _). discriminate.
Qed.
End Any.
End lin3e17_any.

Module lin3e48_abse.
Import lin3s7_blk lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3r20_round lin3r20_jumpc lin3r13_psi lin3e15_psi lin3e15_cross lin3e17_abs.
Local Open Scope N_scope.
Definition regE (w : list ps) : list rt := enc ((2 :: []) ++ dg w ++ [0])%nat.
Lemma regE_phi P w : okG w -> length w = P ->
  enc (fst (phiFN (FE P t1) (idx w))) = regE w /\ snd (phiFN (FE P t1) (idx w)) = t1.
Proof.
  intros Hok Hl. destruct (okG_blk w Hok) as (_ & _ & Hb). rewrite Hl in Hb.
  split; [|reflexivity]. cbn [phiFN fst]. unfold phiEN. rewrite blkFast_eq, Hb. reflexivity.
Qed.
Lemma psiE_G P w : okG w -> length w = P -> psi (FE P t1) (idx w) = (Ev w - Z.of_N (baseF (FE P t1)) + 2 * Z.of_nat P)%Z.
Proof.
  intros Hok Hl. destruct (okG_blk w Hok) as (_ & Hlt & Hb). rewrite Hl in Hlt, Hb.
  pose proof (psi_fam_G (FE P t1) (idx w) (or_intror eq_refl)) as E. cbn [maxSN levF] in E.
  unfold rrF, offF, hdF, rrF in E. cbn [isOdd] in E. rewrite Hb in E. specialize (E ltac:(lia) Hlt). rewrite E. lia.
Qed.
Definition okI (w : list ps) : bool := match okGS w with Some (l, sl) => sl + 2 <=? l | None => false end.
Lemma okI_ok w : okI w = true -> okG w /\ 1 <= idx w.
Proof.
  unfold okI. destruct (okGS w) as [[l sl]|] eqn:E; [|discriminate]. intro H. apply N.leb_le in H.
  destruct (okGS_ok w l sl E) as (A & _ & _ & B). split; [exact A|lia].
Qed.
Fixpoint normG (fuel : nat) (Z : list ps) (j k : N) : option (list ps * N * N) :=
  if okI Z then Some (Z, j, k) else
  match fuel with
  | O => None
  | S f => match rnd Z with (Z', false, e) => normG f Z' (j + 1) (if e then k + 1 else k) | _ => None end
  end.
Lemma normG_val fuel : forall Z j k Zf j' k', normG fuel Z j k = Some (Zf, j', k') ->
  okG Zf /\ 1 <= idx Zf /\ length Zf = length Z /\ Ev Zf = (Ev Z - 4 * Z.of_N (k' - k))%Z /\ k <= k' /\ j <= j'.
Proof.
  induction fuel as [|f IH]; intros Z j k Zf j' k' H; cbn [normG] in H; destruct (okI Z) eqn:K;
    try (injection H as <- <- <-; destruct (okI_ok _ K); repeat split; try assumption; try lia;
         replace (k - k) with 0 by lia; lia); try discriminate.
  destruct (rnd Z) as [[Z' c] e] eqn:E. destruct c; [discriminate|].
  destruct (lin3e17_any.rnd_law _ _ _ _ E) as (L & EE & _). rewrite <- !lin3e17_any.Ew_Ev in EE. cbn [lin3e17_any.b2z] in EE.
  destruct (IH _ _ _ _ _ _ H) as (A & B & C & D & F & G).
  split; [exact A|]. split; [exact B|]. split; [lia|]. destruct e; cbn [lin3e17_any.b2z] in EE; (split; [lia|split; lia]).
Qed.
Fixpoint absI (I : Z) (hs : list N) : Z := match hs with [] => I | h :: hs' => absI (4 * I + 4 - Z.of_N h) hs' end.
Fixpoint sumN (hs : list N) : N := match hs with [] => 0 | h :: hs' => h + sumN hs' end.
End lin3e48_abse.

Module lin3e49_te.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3s7_blk lin3e15_psi lin3e17_word lin3e48_abse.
Local Open Scope N_scope.
Definition pb (b : N) : ps := if b =? 0 then pC else if b =? 1 then pD else pDp.
Lemma pb_cases b : b <= 2 -> (b = 0 /\ pb b = pC) \/ (b = 1 /\ pb b = pD) \/ (b = 2 /\ pb b = pDp).
Proof.
  intro H. destruct (N.eq_dec b 0) as [->|]; [left; auto|]. destruct (N.eq_dec b 1) as [->|]; [right; left; auto|].
  right; right. assert (b = 2) by lia. subst. auto.
Qed.
Lemma cells_pb X b : b <= 2 -> cellsW (X ++ [pb b]) = cellsW X + b.
Proof. intro H. rewrite cellsW_app. destruct (pb_cases b H) as [[-> ->]|[[-> ->]|[-> ->]]]; cbn; lia. Qed.
Section TE.
Variable U : list nat.
Hypothesis HU : Forall (fun x => (x <= 1)%nat) U.
Definition rg (w : list ps) : list rt := enc ((2 :: U) ++ dg w ++ [0])%nat.
Lemma normG_runT fuel : forall Z j k Zf j' k' l n r, normG fuel Z j k = Some (Zf, j', k') ->
  cfgR l n (rg Z) (tc tE *> [S0]^^(4 * N.to_nat (k' - k)) *> r) -[tm]->*
  cfgR l (3 * N.to_nat (j' - j) + n) (rg Zf) (tc tE *> r).
Proof.
  induction fuel as [|f IH]; intros Z j k Zf j' k' l n r H; cbn [normG] in H; destruct (okI Z) eqn:K;
    try (injection H as <- <- <-; replace (k - k) with 0 by lia; replace (j - j) with 0 by lia; apply evstep_refl); try discriminate.
  destruct (rnd Z) as [[Z' c] e] eqn:E. destruct c; [discriminate|].
  destruct (normG_val _ _ _ _ _ _ _ H) as (_ & _ & _ & _ & Hk & Hj).
  pose proof (IH _ _ _ _ _ _ l (3 + n)%nat r H) as R2.
  destruct e.
  - replace (4 * N.to_nat (k' - k))%nat with (4 + 4 * N.to_nat (k' - (k + 1)))%nat by lia. rewrite lpow_add, Str_app_assoc.
    pose proof (wround U Z tE l n ([S0]^^(4 * N.to_nat (k' - (k + 1))) *> r) HU (or_introl eq_refl) _ _ _ E) as R1.
    rewrite addLast_false in R1.
    eapply evstep_trans; [apply progress_evstep; exact R1|].
    replace (3 * N.to_nat (j' - j) + n)%nat with (3 * N.to_nat (j' - (j + 1)) + (3 + n))%nat by lia. exact R2.
  - pose proof (wround U Z tE l n ([S0]^^(4 * N.to_nat (k' - k)) *> r) HU (or_introl eq_refl) _ _ _ E) as R1.
    rewrite addLast_false in R1.
    eapply evstep_trans; [apply progress_evstep; exact R1|].
    replace (3 * N.to_nat (j' - j) + n)%nat with (3 * N.to_nat (j' - (j + 1)) + (3 + n))%nat by lia. exact R2.
Qed.
Lemma ident_m w b l n r : b <= 2 ->
  cfgR l n (rg w) (tc tE *> [S0]^^(N.to_nat b) *> mk6 *> r) = cfgR l n (rg (w ++ [pb b])) (tc tE *> r).
Proof.
  intro H. rewrite (mark_ident (rg w) tE (N.to_nat b) (dgt (N.to_nat b) ++ [T0]) tE l n r eq_refl). f_equal.
  unfold rg. rewrite dg_app, !enc_app.
  destruct (pb_cases b H) as [[-> ->]|[[-> ->]|[-> ->]]]; cbn; rewrite <- ?app_assoc; reflexivity.
Qed.
End TE.
Lemma regET_phi P w : okG w -> length w = P -> enc (fst (phiFN (FE P tE) (idx w))) = rg [] w.
Proof.
  intros Hok Hl. destruct (okG_blk w Hok) as (_ & _ & Hb). rewrite Hl in Hb.
  cbn [phiFN fst]. unfold phiEN. rewrite blkFast_eq, Hb. reflexivity.
Qed.
End lin3e49_te.

Module lin3e50_btrain.
Import lin3r_rules lin3t_round lin3k_phi lin3c3_marker lin3s7_blk lin3e15_psi lin3e49_te.
Local Open Scope N_scope.
Definition Db : list Sym := [S1;S1;S1;S1;S1;S1;S0;S1;S1;S1;S1;S1;S1;S1].
End lin3e50_btrain.

Module lin3e51_blife.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3s3_fdesc lin3s3_vdesc lin3r6_desc lin3d26_debris.
Lemma c_contact7 : forall l r, l {{B}}> [0;1;1;1;1;1;1;1;0] *> r -[tm]->* l <* <[1;1;1;0;1;1;0;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_death1 : forall l r,
  l <* <[1;1;0;0] {{C}}> [1;0; 0;0;1;1;1; 1;1;1; 1;1;1; 1;1;1; 1;1;1] *> [0]^^36 *> r -[tm]->*
  l <* [1]^^32 <* <[0;1;1;0] <* [1]^^8 <* <[0;1;1;0;1;1;1;0] {{C}}> [1;0;0;1;1;1;1] *> r.
Proof. intros l r. cbn [lpow]. es' & l r. Qed.
Lemma contact7 l K Y r :
  CBr l K [] ([S0] *> [S1]^^7%nat *> rs (T1 :: Y) r) -[tm]->* CBr (base (ls l (3%nat :: K)) 2%nat) [3%nat] Y r.
Proof.
  eapply evstep_trans; [|apply st_T1r].
  unfold CBr, base. cbn [rs rc ls lpow Str_app app].
  exact (c_contact7 (ls l K) ([S1;S1;S1] *> rs Y r)).
Qed.
Local Open Scope nat_scope.
(* The vertical register ends at level one without emitting its last pair. *)
Fixpoint frames (vertical : bool) (K : list nat) (q : nat) : list nat :=
  match q with
  | O => K
  | S p => if vertical && (p =? 0) then K else frames vertical K p ++ [2; gtok (S p)]
  end.
Definition levels := frames false.
Definition dstk := levels [3;2;8].
Lemma death1 l0 r : cfgR l0 2 (enc (phiO 1 8)) (tc tE *> [S0]^^36 *> r) -[tm]->* CHr l0 (dstk 1) [T1] ([S1] *> r).
Proof. exact (c_death1 l0 r). Qed.
Definition clO (q s : nat) : nat := rl (enc (phiO q s)).
Lemma dsum_dg_le w : dsum (dg w) <= 3 * length w.
Proof. induction w as [|x w IH]; [cbn; lia|]. cbn [dg length]. rewrite lin3d14_kappa.dsum_app. destruct x; cbn [pdig dsum]; lia. Qed.
Lemma clO_le q s : clO q s <= 9 * q + 13.
Proof.
  unfold clO, phiO. pose proof (dsum_dg_le (blk q (Lp q - 1))) as A. pose proof (dsum_dg_le (blk q (s - 1))) as B0.
  pose proof (dsum_dg_le (blk q (s - Lp q - 1))) as C. rewrite !blk_len in *.
  destruct (s =? 0); [|destruct (s <=? Lp q)]; rewrite rl_enc; cbn [dsum length];
    rewrite ?lin3d14_kappa.dsum_app, ?length_app, ?lin3d14_kappa.dg_len', ?blk_len; cbn [dsum length]; lia.
Qed.
Lemma Lp_ge q : q + 1 <= Lp q.
Proof. induction q as [|q IH]; cbn [Lp]; lia. Qed.
(* A level drops as soon as the incoming length pays for the next
   fresh register. This statement counts the tail on both sides. *)
Definition ladder (v:bool) T q := if v then FVO q else FO q T.
Definition entry q := 2*Lp q-2.
Definition on_level F s l n G r :=
  let '(X,T) := encF F s in cfgR l n X (tc T *> [S0]^^G *> r).
Lemma drop_level v T p s n G g l r : T=tE \/ T=t1 -> 1<=p -> s<=2*Lp (S p) ->
  let F:=ladder v T (S p) in let F':=ladder v T p in
  G+cellsF F s=3*s+12+cellsF F' (entry p)+g ->
  on_level F s l n G r -[tm]->* on_level F' (entry p) (ls l [2;6+3*s+n]) 2 g r.
Proof.
  intros HT Hp Hs F F' E.
  assert (HF:famOK F /\ s<=maxS F) by (unfold F,ladder;destruct v;split;cbn [famOK maxS];auto;lia).
  destruct HF as [A B].
  assert (U:exists X R c, shed_head F X R /\ roundT X R =
    Some (fst (encF F' (entry p)),snd (encF F' (entry p)),c)).
  { unfold F,F',ladder. destruct v.
    - destruct (fresh_V p Hp) as [c P]. do 3 eexists. split;[apply vshed_out_split;exact Hp|exact P].
    - destruct (fresh_O p T HT) as [c P].
      pose proof (shed_O (S p) T ltac:(lia)) as J. replace (S p-1) with p in J by lia.
      do 3 eexists. split;[exact J|exact P]. }
  destruct U as (X & R & c & J & P).
  pose proof (shed_balance F s _ _ _ _ _ A B J P) as L. fold (cellsF F' (entry p)) in L.
  destruct (shed_steps F s n G l r _ _ _ _ _ A B J P ltac:(lia)) as (t & _ & Run).
  replace (G-(usedF F s s+usedEnd F+c)) with g in Run by lia.
  exact (without_counter _ _ _ _ Run).
Qed.
Theorem drop_O T q s n G g l r : T = tE \/ T = t1 -> 2 <= q -> s <= 2 * Lp q ->
  G + clO q s = 3 * s + 12 + clO (q-1) (2 * Lp (q-1) - 2) + g ->
  cfgR l n (enc (phiO q s)) (tc T *> [S0]^^G *> r) -[tm]->*
  cfgR (ls l [2; 6 + 3 * s + n]) 2 (enc (phiO (q-1) (2 * Lp (q-1) - 2))) (tc T *> [S0]^^g *> r).
Proof.
  intros HT Hq Hs E. replace q with (S (q-1)) in Hs |- * at 1 by lia.
  pose proof (drop_level false T (q-1) s n G g l r HT ltac:(lia) Hs) as R.
  replace (S (q-1)) with q in R |- * by lia. apply R.
  unfold ladder,cellsF,encF,entry. cbn [phiF fst snd]. unfold clO in E. lia.
Qed.
Definition Bgap q := 8 * Lp q + 4 * q + 9 - clO q (2 * Lp q - 2).
Lemma Bgap_eq q : Bgap q + clO q (2 * Lp q - 2) = 8 * Lp q + 4 * q + 9.
Proof. unfold Bgap. pose proof (clO_le q (2 * Lp q - 2)). pose proof (Lp_ge q). lia. Qed.
(* For a fixed encoding the offset b is independent of the level,
   so only differences of the two consecutive balances enter the step. *)
Lemma descend v T K W u b (HT:T=tE \/ T=t1)
    (balance:forall p, 1<=p -> Bgap p+cellsF (ladder v T p) (entry p)=8*Lp p+4*p+b)
    (finish:forall l r, on_level (ladder v T 1) 8 l 2 36 r -[tm]->*
      CHr l (frames v K 1) W (u *> r)) q : 1<=q -> forall l g r,
  on_level (ladder v T q) (entry q) l 2 (Bgap q+g) r -[tm]->*
  CHr l (frames v K q) W (u *> [S0]^^g *> r).
Proof.
  induction q as [|q IH];intros H l g r;[lia|]. destruct (Nat.eq_dec q 0) as [->|N].
  - change (Bgap 1) with 36. unfold on_level,encF. rewrite zeros_add. apply finish.
  - pose proof (balance q ltac:(lia)) as A. pose proof (balance (S q) H) as B.
    pose proof (Lp_pos (S q)) as P. eapply evstep_trans.
    { apply (drop_level v T q _ _ _ (Bgap q+g));[exact HT|lia|unfold entry;lia|].
      unfold entry in *. cbn [Lp] in *. lia. }
    eapply evstep_trans;[exact (IH ltac:(lia) _ g r)|].
    cbn [frames]. rewrite (proj2 (Nat.eqb_neq q 0) N), Bool.andb_false_r.
    unfold CHr. rewrite ls_app'.
    replace (6+3*entry (S q)+2) with (gtok (S q)) by (unfold entry,gtok;lia).
    apply evstep_refl.
Qed.
Theorem descent T K W u (HT : T = tE \/ T = t1)
    (finish : forall l r, cfgR l 2 (enc (phiO 1 8)) (tc T *> [S0]^^36 *> r) -[tm]->*
       CHr l (levels K 1) W (u *> r)) q : 1 <= q -> forall l0 D g r, D + clO q (2 * Lp q - 2) = 8 * Lp q + 4 * q + 9 ->
  cfgR l0 2 (enc (phiO q (2 * Lp q - 2))) (tc T *> [S0]^^(D + g) *> r) -[tm]->* CHr l0 (levels K q) W (u *> [S0]^^g *> r).
Proof.
  intros H l D g r E. replace D with (Bgap q) by (pose proof (Bgap_eq q); lia).
  refine (descend false T K W u (9+tlen T) HT _ finish q H l g r).
  intros p _. pose proof (Bgap_eq p) as A.
  unfold ladder,cellsF,encF,entry. cbn [phiF fst snd]. unfold clO in A. lia.
Qed.
Theorem Bdesc q : 1 <= q -> forall l0 D g r, D + clO q (2 * Lp q - 2) = 8 * Lp q + 4 * q + 9 ->
  cfgR l0 2 (enc (phiO q (2 * Lp q - 2))) (tc tE *> [S0]^^(D + g) *> r) -[tm]->* CHr l0 (dstk q) [T1] ([S1] *> [S0]^^g *> r).
Proof. exact (descent tE [3;2;8] [T1] [S1] (or_introl eq_refl) death1 q). Qed.
Lemma wake_fresh p T Y : T = tE \/ T = t1 -> Tp :: T1 :: Y = enc (phiO p (2 * Lp p - 1)) ->
  forall l N g r, N + rl (Tp :: T1 :: Y) = 8 * Lp p + 4 * p + 12 ->
  CBr (base l 2) [3] Y (tc T *> [S0]^^(N + g) *> r) -[tm]->*
  cfgR l 2 (enc (phiO p (2 * Lp p - 2))) (tc T *> [S0]^^(Bgap p + g) *> r).
Proof.
  intros HT EY l N g r HN. destruct (fresh_O p T HT) as [c Hc].
  pose proof (roundT_cells _ _ _ _ _ Hc) as C. rewrite <- EY in C, Hc.
  pose proof (Bgap_eq p) as B. unfold clO in B.
  replace (N + g) with (c + (Bgap p + g)) by lia. rewrite zeros_add.
  exact (after_gadget (base l 2) Y T _ T c ([S0]^^(Bgap p + g) *> r) Hc).
Qed.
Theorem Blife_core p Y : 1 <= p -> Tp :: T1 :: Y = enc (phiO p (2 * Lp p - 1)) ->
  forall l N g r, N + rl (Tp :: T1 :: Y) = 8 * Lp p + 4 * p + 12 ->
  CBr (base l 2) [3] Y ([S0]^^(N + g) *> r) -[tm]->*
  CHr l (dstk p) [T1] ([S1] *> [S0]^^g *> r).
Proof.
  intros Hp EY l N g r HN.
  eapply evstep_trans; [exact (wake_fresh p tE Y (or_introl eq_refl) EY l N g r HN)|].
  exact (Bdesc p Hp l _ g r (Bgap_eq p)).
Qed.
End lin3e51_blife.

Module lin3e51_wake.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3r6_desc lin3c2_coll lin3e50_btrain lin3e51_blife lin3s3_ret.
Local Open Scope nat_scope.
(* At the end of a walk the machine is ready to read two zeros, then v. *)
Definition stack_result (K : list nat) (W : list rt) (r v : side) :=
  Forall (le 2) K /\ lin3w_wipe.startsPO' W = true /\ returned K (rs (tl0 W) r) = v.
Lemma result_run K W r v l : stack_result K W r v ->
  CHr l K W r -[tm]->* CHr l [] [Tp] v.
Proof.
  intros (HK & HW & <-). unfold CHr. rewrite (lin3w_wipe.rs_tl0r W r HW). apply walk_return. exact HK.
Qed.
Lemma result_digits K W r v l D : stack_result K W r v -> D <> [] ->
  CHr (ls l (stk D)) K W r -[tm]->* CHr l [] (enc (inc_head D)) v.
Proof.
  intros H HD.
  eapply evstep_trans; [exact (result_run _ _ _ _ (ls l (stk D)) H)|].
  apply (walk_soundr (stk D) [Tp] _ l v).
  - rewrite (walk_stk D [Tp] HD eq_refl). cbn [tl0]. rewrite app_nil_r. reflexivity.
  - exists (@nil rt). right. reflexivity.
Qed.
Lemma result_digit K W r v l D i : stack_result K W r v ->
  CHr (ls l ((i + 2) :: stk D)) K W r -[tm]->* CHr l [] (enc (inc_head (D ++ [i]))) v.
Proof. intro H. rewrite <- stk_snoc. apply result_digits; [exact H|destruct D; discriminate]. Qed.
Lemma result_extra K W r v l D i : stack_result K W r v -> D <> [] ->
  CHr (ls l ((i + 4) :: stk D)) K W r -[tm]->* CHr l [] (enc (inc_head D ++ [i + 2])) v.
Proof.
  intros H HD. replace (i + 4) with (i + 2 + 2) by lia.
  rewrite <- inc_head_app by exact HD. apply result_digit. exact H.
Qed.
Fixpoint dts (q : nat) : list nat := match q with O => [] | S q' => 6 * Lp q' :: dts q' end.
(* The last pair [2;t] gives two triples of ones. The previous leading
   gap becomes the first gap of the train. *)
Lemma next_pair K W r z q t : 2 <= t ->
  stack_result K W r ([S0]^^(6 * Lp q) *> trainR (dts q) z) ->
  stack_result (K ++ [2;t]) W r ([S0]^^(t-2) *> trainR (dts (S q)) z).
Proof.
  intros Ht (HK & HW & E). split.
  - apply Forall_app. split; [exact HK|repeat constructor; lia].
  - split; [exact HW|]. rewrite returned_app, E. reflexivity.
Qed.
Lemma train_pair K W r z q :
  stack_result K W r ([S0]^^(6 * Lp q) *> trainR (dts q) z) ->
  stack_result (K ++ [2;gtok (S q)]) W r ([S0]^^(6 * Lp (S q)) *> trainR (dts (S q)) z).
Proof.
  intro H. pose proof (next_pair _ _ _ _ _ (gtok (S q)) ltac:(unfold gtok; lia) H) as R.
  replace (gtok (S q) - 2) with (6 * Lp (S q)) in R by (unfold gtok; lia). exact R.
Qed.
Lemma short_pair K W r z p : 1 <= p ->
  stack_result K W r ([S0]^^(6 * Lp (p-1)) *> trainR (dts (p-1)) z) ->
  stack_result (K ++ [2;6 * Lp p - 1]) W r ([S0]^^(6 * Lp p - 3) *> trainR (dts p) z).
Proof.
  intros Hp H. pose proof (Lp_pos p).
  pose proof (next_pair _ _ _ _ _ (6 * Lp p - 1) ltac:(lia) H) as R.
  replace (S (p-1)) with p in R by lia. replace (6 * Lp p - 3) with (6 * Lp p - 1 - 2) by lia. exact R.
Qed.
Lemma result_levels K W r z q : stack_result K W r ([S0]^^6 *> z) ->
  stack_result (levels K q) W r ([S0]^^(6 * Lp q) *> trainR (dts q) z).
Proof. intro H. induction q as [|q IH]; [exact H|exact (train_pair _ _ _ _ _ IH)]. Qed.
Lemma result_B q r :
  stack_result (dstk q) [T1] ([S1] *> r) ([S0]^^(6 * Lp q) *> trainR (dts q) (Db *> r)).
Proof. apply result_levels. repeat split; repeat constructor; lia. Qed.
Lemma zeros_S k (x : side) : [S0]^^k *> S0 >> x = [S0]^^(S k) *> x.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [lpow Str_app app] in *. rewrite IH. reflexivity. Qed.
Section WK.
Variable U : list nat.
Hypothesis HU : Forall (fun x => x <= 1) U.
Definition rgw (w : list ps) : list rt := enc ((2 :: U) ++ dg w ++ [0]).
Lemma sweep_word X w1 c1 e1 l n r : ~ In pBp X -> rndc false X = (w1, c1, e1) ->
  cfgR l n (rgw X) r -[tm]->+ CBr (base l (3 + n)) (stk ((addLast c1 (1 :: U) ++ dg w1) ++ [0])) [] r.
Proof.
  intros Hb E. unfold rgw.
  change (enc ((2 :: U) ++ dg X ++ [0])) with (Tp :: T1 :: enc (U ++ dg X ++ [0])).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  apply sweepE_end. exact (lin3e17_word.sweep_register _ _ _ _ _ HU Hb E).
Qed.
Section Life.
Variables (p : nat) (Y : list rt).
Hypothesis Hp : 1 <= p.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO p (2 * Lp p - 1)).
Variables (N g : nat).
Hypothesis HN : N + rl (Tp :: T1 :: Y) = 8 * Lp p + 4 * p + 12.
Lemma life_walk D l m r : D <> [] ->
  CBr (base l m) (stk D) [] ([S0] *> [S1]^^7 *> rs (T1 :: Y) ([S0]^^(N + g) *> r)) -[tm]->*
  cfgR l m (enc (inc_head (D ++ [1]))) ([S0]^^(6 * Lp p) *> trainR (dts p) (Db *> [S0]^^g *> r)).
Proof.
  intro HD.
  eapply evstep_trans; [apply contact7|].
  eapply evstep_trans; [exact (Blife_core p Y Hp EY _ N g r HN)|].
  exact (result_digit _ _ _ _ (base l m) D 1 (result_B p ([S0]^^g *> r))).
Qed.
End Life.
End WK.
End lin3e51_wake.

Module lin3e51_wakef.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e17_val lin3e51_blife lin3e51_wake.
Local Open Scope N_scope.
Definition fzr (p : nat) : list rt := tl (tl (enc (fst (phiFN (FO p tE) (2 * LpN p - 1))))).
Definition fzB (p : nat) (r : side) : side := [S1]^^7 *> rs (T1 :: fzr p) r.
Definition fzcl (p : nat) : nat := rl (enc (fst (lin3e1b_fastphi2.phiFNW2 (FO p tE) (2 * lin3e0_fastphi.LpF p - 1)))).
Lemma fzr_eq p : (Tp :: T1 :: fzr p) = enc (phiO p (2 * Lp p - 1)).
Proof.
  unfold fzr.
  replace (2 * LpN p - 1) with (N.of_nat (2 * Lp p - 1)) by (rewrite LpN_eq; lia).
  rewrite phiFN_eq. cbn [phiF fst]. unfold phiO.
  destruct (2 * Lp p - 1 =? 0)%nat; [reflexivity|]. destruct (2 * Lp p - 1 <=? Lp p)%nat; reflexivity.
Qed.
Lemma fzcl_eq p : fzcl p = rl (Tp :: T1 :: fzr p).
Proof.
  unfold fzcl. rewrite lin3e1b_fastphi2.phiFNW2_eq, lin3e0_fastphi.LpF_eq, fzr_eq.
  replace (2 * LpN p - 1) with (N.of_nat (2 * Lp p - 1)) by (rewrite LpN_eq; lia).
  rewrite phiFN_eq. reflexivity.
Qed.
Lemma dts_dtsN p : map N.to_nat (dtsN p) = dts p.
Proof.
  induction p as [|p IH]; [reflexivity|]. cbn [dtsN dts map]. rewrite IH, lin3e0_fastphi.LpF_eq, LpN_eq. f_equal. lia.
Qed.
Definition bneed (p : nat) : N := 8 * lin3e0_fastphi.LpF p + 1 - 3 * N.of_nat p.
Definition bchk (p : nat) (g2 : N) : bool := (Nat.leb 1 p && Nat.eqb (fzcl p) (7 * p + 11) && (bneed p <=? g2))%bool.
Lemma bchk_ok p g2 : bchk p g2 = true ->
  (1 <= p)%nat /\ bneed p <= g2 /\ bneed p + 3 * N.of_nat p = 8 * LpN p + 1 /\
  (N.to_nat (bneed p) + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12)%nat.
Proof.
  unfold bchk. intro H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Nat.leb_le in H1. apply Nat.eqb_eq in H2. apply N.leb_le in H3.
  rewrite fzcl_eq in H2. unfold bneed in *. rewrite lin3e0_fastphi.LpF_eq in *. rewrite LpN_eq in *.
  pose proof (Lp_ge p). repeat split; lia.
Qed.
End lin3e51_wakef.

Module lin3e88_norm.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3s7_cells lin3e15_psi lin3e15_cross lin3e17_any lin3e48_abse.
Definition rw (w : list ps) : list ps := fst (fst (rnd w)).
Fixpoint itw (n : nat) (w : list ps) : list ps := match n with O => w | S k => itw k (rw w) end.
Lemma okI_complete w : okG w -> (1 <= idx w)%N -> okI w = true.
Proof.
  intros H H1. destruct (okGS_complete w H) as (l & sl & E). unfold okI. rewrite E.
  destruct (okGS_ok w l sl E) as (_ & _ & _ & Es). apply N.leb_le. lia.
Qed.
Lemma rnd_okG v : okG v -> exists e,
  rnd v = (blkN (length v) (if (idx v =? 0)%N then LpN (length v) - 1 else idx v - 1)%N, (idx v =? 0)%N, e).
Proof.
  intro Hv. destruct (okG_blk v Hv) as (Hf & Hlt & Hb).
  set (p := length v) in *. set (rho := N.to_nat (idx v)).
  assert (Hr : rho < Lp p) by (unfold rho; rewrite LpN_eq in Hlt; lia).
  destruct (rnd_blk p rho Hr) as [e E]. exists e.
  rewrite <- (N2Nat.id (idx v)) in Hb. fold rho in Hb. rewrite blkN_eq in Hb. rewrite Hb in E. rewrite E.
  unfold predw.
  destruct (Nat.eqb_spec rho 0) as [E0|E0]; destruct (N.eqb_spec (idx v) 0) as [E1|E1]; try (unfold rho in *; lia).
  - rewrite <- blkN_eq. repeat f_equal. rewrite LpN_eq. lia.
  - rewrite <- blkN_eq. repeat f_equal. unfold rho. lia.
Qed.
Theorem okG_rnd1 x v : okG v -> okG (rw (x :: v)).
Proof.
  intro Hv. unfold rw. destruct (ps_eq_dec x pBp) as [->|Hx].
  { cbn. split; [exact Hv|exact I]. }
  rewrite (rnd_cons x v Hx). cbn [fst]. destruct (rnd_okG v Hv) as [e E]. rewrite E. cbn [fst snd].
  destruct (okG_blk v Hv) as (Hf & Hlt & Hb).
  set (r' := (if (idx v =? 0)%N then (LpN (length v) - 1)%N else (idx v - 1)%N)).
  assert (Hr' : (r' < LpN (length v))%N) by (unfold r'; destruct (N.eqb_spec (idx v) 0); lia).
  cbn [okG]. split; [apply blk_okG; exact Hr'|]. rewrite blkN_length, (idx_blkN _ _ Hr').
  unfold r'. destruct (N.eqb_spec (idx v) 0); destruct x; cbn [pre pinc]; try congruence; try exact I; lia.
Qed.
Lemma rw_length w : length (rw w) = length w.
Proof. unfold rw, rnd. apply lin3c1_entry.rndc_len. Qed.
Lemma itw_length n : forall w, length (itw n w) = length w.
Proof. induction n as [|n IH]; intro w; [reflexivity|]. cbn [itw]. rewrite IH. apply rw_length. Qed.
Theorem okG_rw w : okG w -> okG (rw w).
Proof. destruct w as [|x v]; [intros _; exact I|]. cbn [okG]. intros [Hv _]. apply okG_rnd1. exact Hv. Qed.
Lemma okG_itw n : forall w, okG w -> okG (itw n w).
Proof. induction n as [|n IH]; intros w H; [exact H|]. cbn [itw]. apply IH, okG_rw, H. Qed.
Lemma nfrz_len w : (N.to_nat (nfrz w) <= length w)%nat.
Proof. induction w as [|x v IH]; [cbn; lia|]. cbn [nfrz length]. destruct (nfz x); lia. Qed.
Lemma nfrz_rw w : (nfrz (rw w) <= nfrz w + 1)%N.
Proof.
  unfold rw. destruct (rnd w) as [[w' c] e] eqn:E. cbn [fst].
  destruct (rnd_law w w' c e E) as (_ & _ & [(-> & Hb & _) | (-> & EF & _)]).
  - destruct (rndc_law w true w' c true Hb E) as (_ & _ & _ & HF & _). cbn [b2n] in HF. lia.
  - lia.
Qed.
Lemma reach m : forall u s, okG s -> (2 * length u + N.to_nat (nfrz (u ++ s)) <= m)%nat ->
  exists n, (n <= m)%nat /\ okG (itw n (u ++ s)).
Proof.
  induction m as [|m IH]; intros u s Hs Hm.
  - destruct u; [|cbn [length] in Hm; lia]. exists O. split; [lia|exact Hs].
  - destruct u as [|y u'] eqn:EU; [exists O; split; [lia|exact Hs]|]. rewrite <- EU in *.
    assert (Hne : u <> []) by (subst u; discriminate). clear EU y u'.
    destruct (bfree_or_split u) as [Hb | (a & b & -> & Ha)].
    + destruct (exists_last Hne) as (u0 & x & ->).
      assert (Hb0 : ~ In pBp u0) by (intro; apply Hb, in_or_app; left; assumption).
      assert (ER : rw ((u0 ++ [x]) ++ s) = fst (fst (rndc (snd (fst (rnd (x :: s)))) u0)) ++ rw (x :: s)).
      { rewrite <- app_assoc. cbn [app]. unfold rw at 1, rnd at 1. rewrite (rndc_app u0 Hb0 true (x :: s)).
        unfold rw. fold (rnd (x :: s)). destruct (rnd (x :: s)) as [[t' c] e]. cbn [fst snd].
        destruct (rndc c u0) as [[u1 c1] e1]. reflexivity. }
      set (u1 := fst (fst (rndc (snd (fst (rnd (x :: s)))) u0))) in ER.
      assert (L1 : length u1 = length u0) by apply lin3c1_entry.rndc_len.
      pose proof (nfrz_rw ((u0 ++ [x]) ++ s)) as HF. rewrite ER in HF.
      rewrite length_app in Hm. cbn [length] in Hm.
      destruct (IH u1 (rw (x :: s)) (okG_rnd1 x s Hs) ltac:(lia)) as (n & Hn & Hok).
      exists (S n). split; [lia|]. cbn [itw]. rewrite ER. exact Hok.
    + assert (ER : rw ((a ++ pBp :: b) ++ s) = (fst (fst (rndc false a)) ++ pC :: b) ++ s).
      { rewrite <- !app_assoc. cbn [app]. unfold rw, rnd. rewrite (rndc_split a (b ++ s) true Ha).
        destruct (rndc false a) as [[a1 c1] e1]. reflexivity. }
      set (a1 := fst (fst (rndc false a))) in ER.
      assert (L1 : length a1 = length a) by apply lin3c1_entry.rndc_len.
      assert (HF : (nfrz (rw ((a ++ pBp :: b) ++ s)) < nfrz ((a ++ pBp :: b) ++ s))%N).
      { unfold rw. destruct (rnd ((a ++ pBp :: b) ++ s)) as [[w' c] e] eqn:E. cbn [fst].
        destruct (rnd_law _ w' c e E) as (_ & _ & [(-> & Hb & _) | (-> & EF & _)]); [|lia].
        exfalso. apply Hb. apply in_or_app. left. apply in_or_app. right. left. reflexivity. }
      rewrite ER in HF. rewrite !length_app in Hm. cbn [length] in Hm.
      destruct (IH (a1 ++ pC :: b) s Hs) as (n & Hn & Hok).
      { rewrite length_app. cbn [length]. lia. }
      exists (S n). split; [lia|]. cbn [itw]. rewrite ER. exact Hok.
Qed.
Lemma itw_add a : forall b w, itw (a + b) w = itw b (itw a w).
Proof. induction a as [|a IH]; intros b w; [reflexivity|]. cbn [Nat.add itw]. apply IH. Qed.
Local Open Scope nat_scope.
(* The last symbol is either unmarked, saving one unit in nfrz, or
   already a canonical singleton. In both cases there is time to take
   one more round if normalization lands at index zero. *)
Lemma reach_pos w : w <> [] -> exists i, i <= 3 * length w /\ okG (itw i w) /\ (1 <= idx (itw i w))%N.
Proof.
  intro NE. assert (H : exists n, n < 3 * length w /\ okG (itw n w)).
  { destruct (exists_last NE) as (u & x & ->).
    destruct (nfz x) eqn:E.
    - destruct (reach (3 * length u + 2) (u ++ [x]) [] I) as (n & H & K).
      { rewrite app_nil_r, nfrz_app, length_app. cbn [length nfrz]. rewrite E. pose proof (nfrz_len u). lia. }
      rewrite app_nil_r in K. exists n. rewrite length_app. cbn [length]. split; [lia|exact K].
    - assert (G : okG [x]) by (destruct x; try discriminate; (split; [exact I|reflexivity])).
      destruct (reach (3 * length u + 1) u [x] G) as (n & H & K).
      { rewrite nfrz_app. cbn [nfrz]. rewrite E. pose proof (nfrz_len u). lia. }
      exists n. rewrite length_app. cbn [length]. split; [lia|exact K]. }
  destruct H as (k & K & G). destruct (N.eqb_spec (idx (itw k w)) 0) as [Z|Z].
  - exists (k + 1). split; [lia|]. rewrite itw_add. split; [apply okG_itw; exact G|].
    destruct (rnd_okG _ G) as [e E]. cbn [itw]. unfold rw. rewrite E, Z, N.eqb_refl. cbn [fst].
    rewrite itw_length. assert (L : (1 < LpN (length w))%N).
    { destruct w; [congruence|]. cbn [length]. rewrite LpN_S. pose proof (LpN_pos (length w)). lia. }
    rewrite idx_blkN; lia.
  - exists k. split; [lia|]. split; [exact G|lia].
Qed.
End lin3e88_norm.

Module lin3e51_sweepv.
Import lin3d25_train lin3d28_dd lin3e50_btrain lin3e51_wakef.
Local Open Scope N_scope.
Inductive sobj := OA (gs : list N) (g : N) | OT (hs : list N) (g : N).
Fixpoint objsV (os : list sobj) (rr : side) : side :=
  match os with
  | [] => rr
  | OA gs g :: t => trainR (map N.to_nat gs) (Dd *> [S0]^^(N.to_nat g) *> objsV t rr)
  | OT hs g :: t => trainR (map N.to_nat hs) (Db *> [S0]^^(N.to_nat g) *> objsV t rr)
  end.
End lin3e51_sweepv.

Module lin3e51_vseg.
Import lin3e17_val lin3e48_abse.
Local Open Scope N_scope.
Fixpoint dsegN (q0 m : nat) : list N := match m with O => [] | S m' => 6 * lin3e0_fastphi.LpF (q0 + m') :: dsegN q0 m' end.
Lemma dtsN_dseg p : dtsN p = dsegN 0 p.
Proof. induction p as [|p IH]; [reflexivity|]. cbn [dtsN dsegN Nat.add]. rewrite IH. reflexivity. Qed.
Lemma six_L j : 6 * lin3e0_fastphi.LpF j + 2 = 2 * 4 ^ N.of_nat (S j).
Proof. rewrite lin3e0_fastphi.LpF_eq. pose proof (lin3e0_fastphi.LpN_q j). lia. Qed.
Lemma six_LZ j : (Z.of_N (6 * lin3e0_fastphi.LpF j) = 8 * 4 ^ Z.of_nat j - 2)%Z.
Proof.
  pose proof (six_L j) as H. apply (f_equal Z.of_N) in H.
  rewrite N2Z.inj_add, !N2Z.inj_mul, N2Z.inj_pow, nat_N_Z in H. change (Z.of_N 2) with 2%Z in H. change (Z.of_N 4) with 4%Z in H.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in H by lia. lia.
Qed.
Lemma six_mod j : (6 * lin3e0_fastphi.LpF j) mod 4 = 2.
Proof.
  pose proof (six_L j) as H. rewrite Nat2N.inj_succ, N.pow_succ_r' in H.
  replace (6 * lin3e0_fastphi.LpF j) with (2 + (2 * 4 ^ N.of_nat j - 1) * 4) by lia.
  rewrite N.Div0.mod_add. reflexivity.
Qed.
Lemma absI_dseg q0 m : forall I,
  (15 * absI I (dsegN q0 m) = 15 * 4 ^ Z.of_nat m * I - 8 * 4 ^ Z.of_nat q0 * (4 ^ Z.of_nat m * 4 ^ Z.of_nat m - 1) + 30 * (4 ^ Z.of_nat m - 1))%Z.
Proof.
  induction m as [|m IH]; intro I; [cbn [dsegN absI]; change (4 ^ Z.of_nat 0)%Z with 1%Z; lia|].
  cbn [dsegN absI]. rewrite IH, six_LZ, Nat2Z.inj_add, Z.pow_add_r, Nat2Z.inj_succ, Z.pow_succ_r by lia.
  ring.
Qed.
Definition absIseg (q0 m : nat) (I : Z) : Z :=
  ((15 * 4 ^ Z.of_nat m * I - 8 * 4 ^ Z.of_nat q0 * (4 ^ Z.of_nat m * 4 ^ Z.of_nat m - 1) + 30 * (4 ^ Z.of_nat m - 1)) / 15)%Z.
Lemma absIseg_eq q0 m I : absIseg q0 m I = absI I (dsegN q0 m).
Proof. unfold absIseg. rewrite <- absI_dseg, Z.mul_comm. apply Z.div_mul. lia. Qed.
End lin3e51_vseg.

Module lin3e58_hand.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c1_entry lin3e51_wake.
Lemma c_bounce : forall l r, l {{B}}> [1;1;0;1;1;1;1;1;1] *> r -[tm]->* l {{C}}> [1;0;0;0;0;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_base2 : forall l r, l <* <[1;1;0] {{B}}> [1;0] *> r -[tm]->* l <* <[1;1;0;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Local Open Scope nat_scope.
Lemma base2 l K R r : CBr l (2 :: K) [] ([S1] *> rs (T1 :: R) r) -[tm]->* CBr (base (ls l K) 2) [3] R r.
Proof.
  eapply evstep_trans; [|apply st_T1r].
  unfold CBr, base. cbn [rs rc ls lpow Str_app app].
  exact (c_base2 (ls l K) ([S1;S1;S1] *> rs R r)).
Qed.
Lemma bounce8 l K R r :
  CBr l K [] ([S1] *> [S1]^^7 *> rs (T1 :: T0 :: R) r) -[tm]->* CHr l (2 :: 2 :: K) [Tp; Tp; Tp] ([S1;S1;S1;S1] *> rs R r).
Proof.
  change ([S1] *> [S1]^^7 *> rs (T1 :: T0 :: R) r) with (rs [T0; T0] ([S1;S1;S0;S1;S1;S1;S1;S1;S1] *> rs R r)).
  eapply evstep_trans; [apply st_T0r|]. eapply evstep_trans; [apply st_T0r|].
  unfold CBr, CHr. cbn [rs rc Str_app app].
  exact (c_bounce (ls l (2 :: 2 :: K)) (rs R r)).
Qed.
Lemma phiO_split p : 2 <= p ->
  phiO p (2 * Lp p - 1) = 2 :: 0 :: 1 :: 0 :: dg (blk (p - 1) (Lp (p - 1) - 3)) ++ [0] /\
  phiO (p - 1) (2 * Lp (p - 1) - 2) = 2 :: 0 :: dg (blk (p - 1) (Lp (p - 1) - 3)) ++ [0].
Proof.
  intro Hp. destruct p as [|p]; [lia|]. replace (S p - 1) with p by lia.
  pose proof (Lp_ge5 p ltac:(lia)) as H5. unfold phiO. cbn [Lp].
  replace (2 * (4 * Lp p + 1) - 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (2 * (4 * Lp p + 1) - 1 <=? 4 * Lp p + 1) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (2 * Lp p - 2 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (2 * Lp p - 2 <=? Lp p) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (2 * (4 * Lp p + 1) - 1 - (4 * Lp p + 1) - 1) with (4 * Lp p - 1) by lia.
  replace (2 * Lp p - 2 - Lp p - 1) with (Lp p - 3) by lia.
  rewrite (blkS_A p (4 * Lp p - 1)) by lia.
  replace (4 * Lp p - 1 - 3 * Lp p - 2) with (Lp p - 3) by lia.
  split; reflexivity.
Qed.
Definition hcost (p : nat) : nat := if snd (rnd (blk (p - 1) (Lp (p - 1) - 3))) then 4 else 0.
Lemma woken_round p : 2 <= p ->
  roundT (enc (phiO (p - 1) (2 * Lp (p - 1) - 2))) t1 = Some (enc (phiO (p - 1) (2 * Lp (p - 1) - 3)), t1, hcost p).
Proof.
  intro Hp. destruct (phiO_split p Hp) as [_ E2]. rewrite E2.
  destruct p as [|p]; [lia|]. replace (S p - 1) with p in * by lia.
  pose proof (Lp_ge5 p ltac:(lia)) as H5.
  destruct (rnd_blk p (Lp p - 3) ltac:(lia)) as [e He].
  pose proof (bridge [0] (blk p (Lp p - 3)) t1 ltac:(repeat constructor) (or_intror eq_refl)) as HB. rewrite He in HB.
  unfold hcost. replace (S p - 1) with p by lia. rewrite He. cbn [snd].
  cbn [app] in HB. rewrite HB.
  unfold predw. replace (Lp p - 3 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia). cbn [addLast].
  unfold phiO.
  replace (2 * Lp p - 3 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (2 * Lp p - 3 <=? Lp p) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (2 * Lp p - 3 - Lp p - 1) with (Lp p - 3 - 1) by lia. reflexivity.
Qed.
Section HAND.
Variable U : list nat.
Hypothesis HU : Forall (fun x => x <= 1) U.
Variables (p : nat) (Y : list rt).
Hypothesis Hp : 2 <= p.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO p (2 * Lp p - 1)).
Lemma Y_split : exists Z, Y = T0 :: T1 :: T0 :: Z /\ Tp :: T1 :: T0 :: Z = enc (phiO (p - 1) (2 * Lp (p - 1) - 2)).
Proof.
  destruct (phiO_split p Hp) as [E1 E2]. rewrite E1 in EY. rewrite E2.
  exists (enc (dg (blk (p - 1) (Lp (p - 1) - 3)) ++ [0])). split; [|reflexivity].
  cbn [enc dt repeat app] in EY. injection EY as ->. reflexivity.
Qed.
Lemma hand_round1 X w1 e1 l n Z r : ~ In pBp X -> rndc false X = (w1, false, e1) ->
  cfgR l n (rgw U X) (tc t1 *> [S1]^^7 *> rs (T1 :: T0 :: T1 :: T0 :: Z) r) -[tm]->+
  cfgR l (3 + n) (enc ((2 :: U) ++ dg w1 ++ [0; 0; 0; 2])) (tc t1 *> rs (T1 :: T0 :: Z) r).
Proof.
  intros Hb E.
  eapply progress_evstep_trans; [exact (sweep_word U HU X w1 false e1 l n _ Hb E)|].
  rewrite addLast_false.
  set (D := (1 :: U) ++ dg w1).
  eapply evstep_trans; [exact (bounce8 (base l (3 + n)) (stk (D ++ [0])) (T1 :: T0 :: Z) r)|].
  replace (2 :: 2 :: stk (D ++ [0])) with (stk (D ++ [0; 0; 0])).
  2:{ replace (D ++ [0; 0; 0]) with (((D ++ [0]) ++ [0]) ++ [0]) by (rewrite <- !app_assoc; reflexivity). rewrite !stk_snoc. reflexivity. }
  assert (HW : walk (stk (D ++ [0; 0; 0])) [Tp; Tp; Tp] = Some (enc (inc_head (D ++ [0; 0; 0])) ++ [Tp; Tp])).
  { rewrite walk_stk by (try reflexivity; intro Hn; apply app_eq_nil in Hn; destruct Hn; discriminate). reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l (3 + n)) _ HW (ex_intro _ [Tp; Tp] (or_intror eq_refl)))|].
  unfold cfgR, CHr, D. cbn [app inc_head]. rewrite <- !app_assoc. cbn [app].
  replace (enc (2 :: U ++ dg w1 ++ [0; 0; 0; 2])) with (enc (2 :: U ++ dg w1 ++ [0; 0; 0]) ++ [Tp; T1]).
  2:{ change (2 :: U ++ dg w1 ++ [0; 0; 0; 2]) with ((2 :: U) ++ dg w1 ++ [0; 0; 0; 2]).
      change (2 :: U ++ dg w1 ++ [0; 0; 0]) with ((2 :: U) ++ dg w1 ++ [0; 0; 0]).
      rewrite !enc_app, <- !app_assoc. reflexivity. }
  rewrite !rs_app. apply evstep_refl.
Qed.
Lemma hand_round2 w1 w2 c2 e2 l n Z r : ~ In pBp w1 -> rndc false w1 = (w2, c2, e2) ->
  Tp :: T1 :: T0 :: Z = enc (phiO (p - 1) (2 * Lp (p - 1) - 2)) ->
  cfgR l n (enc ((2 :: U) ++ dg w1 ++ [0; 0; 0; 2])) (tc t1 *> rs (T1 :: T0 :: Z) (tc t1 *> [S0]^^(hcost p) *> r)) -[tm]->+
  cfgR (ls (base l (3 + n)) (3 :: 3 :: 2 :: stk (addLast c2 (1 :: U) ++ dg w2))) 2
       (enc (phiO (p - 1) (2 * Lp (p - 1) - 3))) (tc t1 *> r).
Proof.
  intros Hb E EZ.
  change (enc ((2 :: U) ++ dg w1 ++ [0; 0; 0; 2])) with (Tp :: T1 :: enc (U ++ dg w1 ++ [0; 0; 0; 2])).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  set (V := addLast c2 (1 :: U) ++ dg w2).
  assert (HS : sweepE [3] (enc (U ++ dg w1 ++ [0; 0; 0; 2])) = End (2 :: 3 :: 3 :: 2 :: stk V)).
  { rewrite !enc_app. change [3] with (stk [1]). rewrite sw01 by exact HU. cbn [app].
    rewrite (sw_pairs w1 (1 :: U) _) by (discriminate || exact Hb). rewrite E. fold V.
    assert (HVn : V <> []).
    { unfold V. intro Hn. apply app_eq_nil in Hn. destruct Hn as [Hn _]. revert Hn. apply addLast_ne. discriminate. }
    destruct (exists_last HVn) as [V' [v0 ->]]. rewrite stk_snoc.
    reflexivity. }
  eapply evstep_trans; [apply (sweepE_end _ [3] _ _ _ HS)|].
  eapply evstep_trans; [exact (base2 (base l (3 + n)) (3 :: 3 :: 2 :: stk V) (T0 :: Z) (tc t1 *> [S0]^^(hcost p) *> r))|].
  pose proof (woken_round p Hp) as HR. rewrite <- EZ in HR.
  exact (after_gadget _ _ _ _ _ _ r HR).
Qed.
Theorem hand_contact X w1 e1 w2 c2 e2 l n r : ~ In pBp X -> rndc false X = (w1, false, e1) ->
  ~ In pBp w1 -> rndc false w1 = (w2, c2, e2) ->
  cfgR l n (rgw U X) (tc t1 *> [S1]^^7 *> rs (T1 :: Y) (tc t1 *> [S0]^^(hcost p) *> r)) -[tm]->+
  cfgR (ls (base l (6 + n)) (3 :: 3 :: 2 :: stk (addLast c2 (1 :: U) ++ dg w2))) 2
       (enc (phiO (p - 1) (2 * Lp (p - 1) - 3))) (tc t1 *> r).
Proof.
  intros Hb E Hb1 E1. destruct Y_split as (Z & -> & EZ).
  eapply progress_trans; [exact (hand_round1 X w1 e1 l n Z _ Hb E)|].
  exact (hand_round2 w1 w2 c2 e2 l (3 + n) Z r Hb1 E1 EZ).
Qed.
End HAND.
End lin3e58_hand.

Module lin3e82_step.
Import lin3e17_any.
Local Open Scope N_scope.
Lemma Ew_4 w : exists z, Ew w = (4 * z)%Z.
Proof.
  induction w as [|x v [z IH]]; [exists 0%Z; reflexivity|]. cbn [Ew]. rewrite p4S, IH.
  exists (edg x * 4 ^ Z.of_nat (length v) + z)%Z. ring.
Qed.
End lin3e82_step.

Module lin3e54_endl.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e51_wakef.
Local Open Scope N_scope.
Definition fzcellsW (p : nat) : list Sym :=
  [S1;S1;S1;S1;S1;S1;S1] ++ flat (T1 :: tl (tl (enc (fst (lin3e1b_fastphi2.phiFNW2 (FO p tE) (2 * lin3e0_fastphi.LpF p - 1)))))).
Lemma fzcellsW_eq p r : fzcellsW p *> r = fzB p r.
Proof.
  unfold fzcellsW, fzB, fzr. rewrite lin3e1b_fastphi2.phiFNW2_eq, lin3e0_fastphi.LpF_eq, rs_flat, Str_app_assoc. reflexivity.
Qed.
End lin3e54_endl.
