From Coq Require Import List Arith NArith ZArith Bool Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import d18_to_d26_hand r_to_t_count e126_to_e402_gate e107_to_e472_return e111_conv_to_int e131_to_f79_base e17_to_e54_endl
 e51_to_e107_sweep e51_to_z07_low e54_to_e90_res e93_to_e191_boundary c3_to_d16_seeds.
From L3 Require lin3k_phi lin3b1_jump lin3e82_word lin3e93_sweep lin3e105_skel lin3e126_frz2 lin3e131_frzt1 lin3e51_vbf.
Import ListNotations lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e90_dig lin3e126_frz2 lin3b1_jump lin3d25_train lin3d28_dd lin3e51_wakef
 lin3e82_word lin3e93_sweep lin3e105_skel lin3e107_frzv lin3e107_cfold lin3e111_marg lin3e123_tg lin3e131_frzt1 lin3e131_frzv3 lin3zg_touch
 lin3f79_pot lin3f79_base lin3e126_read lin3f79_train lin3e51_blife lin3c1_entry lin3e51_vb.
Local Open Scope nat_scope.
Unset Lia Cache. Unset Nia Cache.

(* The only part of a contact that depends on the tape to its right.
   This is shared by single words, short words and ladder rungs. *)
Definition impact t b (obj beh:side->side) N : Prop :=
  match t with
  | FromE => lin3zg_core.Touches tE tE (aftE b) (fun r => [S0]^^b *> obj r) beh N
  | FromOdd => exists Y far, (forall r, obj r=[S1]^^7 *> rs (T1::Y) (far r)) /\ Dies Y far beh N
  | FromEven | FromV1 => exists Y far, (forall r, obj r=fzV Y (far r)) /\
     forall D K l n r, sweepE [3] (enc D) = End (stkL (0 :: K)) ->
       cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) (far r)) -[tm]->+
       cfgR l (3+n) (enc (2 :: rev K)) ([S0]^^(N-3) *> beh r)
  | FromV2 | FromV3 => forall l g D L m r, l<=1 -> 2<=g<=3 -> D<>[] ->
       CBr (base L m) (stk D) [] (tc (tailOf l) *> [S0]^^g *> obj r) -[tm]->*
       cfgR L m (enc (inc_head D ++ [l+g+2])) ([S0]^^N *> beh r)
  end.
Definition vacant t N := match t with
  | FromOdd => N-6 | FromEven | FromV1 => N-3 | _ => N end.

Lemma contact_cost t Hd q I m g A B : 2 <= q -> Mg (sourceK t, Hd, q, I) m -> (BQ q <= m)%Z -> (0 <= g)%Z -> (Z.of_nat A <= Z.of_nat B + 16 * g + 1000)%Z ->
  let s := (sourceK t, Hd, q, I) in let a := next (contact t) s g in (16 * ivS a + Z.of_nat A <= 16 * ivS s + Z.of_nat B + Phi a - Phi s)%Z.
Proof.
  intros Q M D G C s a. pose proof (BQ_ge q). pose proof (four_pos q).
  assert (L : Law s (A - B) a).
  { apply next_cost; [exact (Mg_hok _ _ _ _ _ M)|lia|destruct t; cbn; lia|destruct t; cbn; lia|destruct t; cbn; lia| |lia].
    destruct Hd as [|h [|? ?]]; cbn [Mg] in M; [lia|destruct M as [Hh M]; nia|contradiction]. }
  unfold Law in L. lia.
Qed.
(* ran : a landing is the run of its machine law;  turn_law : the landing of a register with head digit 0, for a law with its own bounds;
   turns : the landing of a turn, without and with a head digit; the margin m pays the polynomial bounds of the laws. *)
Ltac ran := intros l n r; cbv beta;
  try match goal with EZ : forall r, _ r = fzV _ _ |- _ => rewrite EZ | EZ : forall r, _ r = [S1]^^7 *> _ |- _ => rewrite EZ end;
  match goal with Run : forall l n r, _ |- _ => first [apply Run|apply progress_evstep, Run] end.
Ltac law_at L X T := pose proof (L X) as T; cbn [length hv Z.of_nat Pos.of_succ_nat Z.add Pos.add] in T; feed T.
Ltac turn_law L := let T := fresh in
  match goal with |- Lands _ _ _ _ ?X _ _ _ _ => law_at L X T end;
  destruct T as (Hd' & W & j & c & H9 & N9 & A1 & A3 & A4 & A5 & Run); cbn [length hv] in N9, A3, A4;
  lazymatch goal with
  | |- Lands _ _ _ _ _ _ _ _ (_, [_], _, _) => destruct Hd' as [|h9 [|? ?]]; [discriminate N9| |discriminate H9]; apply Nat.leb_le in H9;
    assert (h9 = 0) as -> by (apply (proj1 (head_of W h9 _ A1 H9 eq_refl)); lia); exists [0], W, j, c
  | _ => destruct Hd'; [|exfalso; clear - N9; cbn [length] in N9; lia]; exists (@nil nat), W, j, c
  end;
  split; [intros ->; cbn [length] in *; lia|]; split; [reflexivity|]; split; [lia|]; split; [apply sst_eq; lia|ran].
Ltac num := cbn [contact turn kind more plus]; rewrite ?p4_0, ?p4_1; try assumption; try reflexivity.
Ltac heads Hd M := destruct Hd as [|h [|? ?]]; cbn [Mg] in M; [| |contradiction];
  (split; [cbn [hv]; lia|]; intros X HX LX EX EL; cbn [hv] in EL; subst).
Ltac turns Hd M m L := let T := fresh in let V := fresh "V" in pose proof L as V; heads Hd M;
  match goal with |- Lands _ _ ?H _ ?X _ _ _ _ => law_at (V H) X T end;
  destruct T as (Hd' & W & j & c & H9 & N9 & A1 & A3 & A4 & A5 & Run); cbn [length] in N9, A3, A4;
  match goal with
  | |- Lands _ _ [] _ _ _ _ _ _ => destruct Hd' as [|h9 [|? ?]]; [discriminate N9| |discriminate H9]; apply Nat.leb_le in H9;
    apply (land_turn0 _ _ _ _ _ _ _ _ _ _ h9 W j c m); num; first [ran|lia]
  | |- Lands _ _ [_] _ _ _ _ _ _ => destruct Hd'; [|exfalso; clear - N9; cbn [length] in N9; lia];
    apply (land_turn _ _ _ _ _ _ _ _ _ _ _ W j c); num; first [ran|lia]
  end.

Theorem contact_lands t Hd q I m N obj beh :
  2<=q -> accepts t (bres I) -> Mg (sourceK t,Hd,q,I) m -> (BQ q<=m)%Z ->
  (BQ q<=Z.of_nat N)%Z -> impact t (bres I) obj beh N ->
  LandsAll (sourceK t) (kind (contact t)) Hd q I (vacant t N) obj beh (next (contact t) (sourceK t,Hd,q,I) (Z.of_nat N)).
Proof.
  intros Q A M B R T. pose proof (passes_nn (Z.of_nat q) ltac:(lia)).
  unfold LandsAll,lval. unfold BQ in *. cbv zeta in *. nz.
  pose proof (p4_eq q) as PE. pose proof (four_pos q) as PP.
  pose proof (lin3e105_skel.bres_lt I) as BI.
  destruct t; cbn [accepts sourceK impact vacant] in *.
  - assert ((oE (bres I)<=4)%Z) by (destruct (bres I) as [|[|b]];cbn [oE];lia).
    turns Hd M m (touchE (bres I) _ _ _ ltac:(lia) T).
  - destruct T as (Y & far & EZ & T).
    assert (exists c0, c0<=1 /\ bres I=1+2*c0) as (c0 & Hc & E) by (destruct A; [exists 0|exists 1];lia).
    rewrite E.
    turns Hd M m (touch1 c0 _ _ _ _ Hc T).
  - destruct T as (Y & far & EZ & T).
    assert (exists e, e<=1 /\ bres I=2*e) as (e & He & E) by (destruct A; [exists 0|exists 1];lia).
    rewrite E. heads Hd M; [|destruct M as [Hh M]; destruct h as [|[|h]]; [| |lia]].
    all: match goal with |- Lands _ _ ?H _ _ _ _ _ _ => destruct (frozen_t1_law e He _ _ _ _ T H X eq_refl) as (Hd' & W & j & c & H9 & N9 & A1 & A3 & A4 & [A5 _] & Run); cbn [length hv] in *; [lia..|] end.
    1: destruct Hd'; [|discriminate N9].
    2,3: destruct Hd' as [|h9 [|? ?]]; [discriminate N9| |discriminate H9]; apply Nat.leb_le in H9; destruct (head_of W h9 _ A1 H9 eq_refl) as [D0 D1].
    2: assert (h9 = 0) as -> by (apply D0; lia).
    3: assert (h9 = 1) as -> by (apply D1; lia).
    all: apply (land_keep _ _ _ _ _ _ _ _ _ _ _ W j c); num; first [ran|lia].
  - destruct T as (Y & far & EZ & T). rewrite A.
    turns Hd M m (frozen_V_laws _ _ _ _ T).
  - rewrite A.
    turns Hd M m (objV_g23 _ _ _ T 2 ltac:(lia)).
  - rewrite A.
    turns Hd M m (objV_g23 _ _ _ T 3 ltac:(lia)).
Qed.

(* The incoming margin determines the new register before we
   choose the object that caused this contact. *)
Definition prepared t b N s a :=
  exists Hd q I m, s=(sourceK t,Hd,q,I) /\ a=next (contact t) (sourceK t,Hd,q,I) (Z.of_nat N) /\
    2<=q /\ bokP b (bres I) /\ accepts t (bres I) /\ Mg (sourceK t,Hd,q,I) m /\
    (BQ q<=m /\ BQ q<=Z.of_nat N)%Z.
Lemma impact_first t b N s a obj beh A B :
  prepared t b N s a -> isWord obj A ->
  A<=B+16*N+N.to_nat 1000 ->
  (forall d, d<4 -> bokP b d -> impact t d obj beh N) ->
  First s obj A beh B a.
Proof.
  intros (Hd & q & I & m & -> & -> & Q & J & Acc & M & L & R) O C T. split; [exact O|]. intros W G HR. split.
  - refine (contact_cost t Hd q I m _ _ _ Q M L _ _); lia.
  - exact (land_step _ _ _ _ _ _ _ _ _ (fun _ => contact_lands t Hd q I m N _ _ Q Acc M L R (T _ (lin3e105_skel.bres_lt I) J)) W G HR).
Qed.

(* The word of a stopped register is an object for every contact. Behind an even gap on the side t1, and one blank on the side V,
   the register opens it one pair further on and leaves a train one size smaller. *)
Theorem word_impact t v T p Y U n g d obj : let u := train_size t p in
  T=tE \/ T=t1 -> 1<=p -> (u<p -> 2<=u) -> encF (ladder v T p) (2*Lp p-1) = (Tp::T1::Y,U) ->
  n+rl (Tp::T1::Y)+tlen U = 8*Lp u+4*p+3+closing v T -> d<4 ->
  (forall r, obj r = [S1]^^7 *> rs (T1::Y) (tc U *> [S0]^^(n+g) *> r)) -> impact t d obj (train (endW v T) u g) (6*Lp u).
Proof.
  intros u HT Hp Hu E H D O.
  assert (Full : u=p -> OneLife Y (fun r => tc U *> [S0]^^(n+g) *> r) (train (endW v T) u g) (6*Lp u)).
  { intros ->. apply (word_life v T p Y U n g HT (fun _ => Hp) E). lia. }
  assert (Open : u=p-1 -> u<p -> exists Y2, (forall r, obj r = fzV Y2 (tc U *> [S0]^^(n+g) *> r)) /\
    forall D0 K l m r, sweepE [3] (enc D0) = End (stkL (0 :: K)) ->
      cfgR l m (enc (2 :: D0)) (tc t1 *> rs (T1 :: Y2) (tc U *> [S0]^^(n+g) *> r)) -[tm]->+
      cfgR l (3+m) (enc (2 :: rev K)) ([S0]^^(6*Lp u-3) *> train (endW v T) u g r)).
  { intros Eu Lu. specialize (Hu Lu). replace p with (S u) in E by lia.
    destruct (next_open (if v then None else Some T) u ltac:(lia)) as (Y2 & U2 & E2 & E1).
    fold (ladder v T u) (entry u) in E2. fold (ladder v T (S u)) in E1. rewrite E in E1. injection E1 as -> ->.
    exists Y2. split; [exact O|]. pose proof (Bgap_cells v T u ltac:(lia)) as B. unfold cellsF in B. rewrite E2 in B.
    cbn [fst snd rl rtl] in B, H. replace n with (Bgap u) by lia.
    exact (second_life v T u Y2 U2 g HT ltac:(lia) (fun _ => Hu) E2). }
  destruct t; cbn [impact train_size] in *.
  - intros D0 K l m r. rewrite O. exact (touch_wakes d _ _ _ _ ltac:(lia) (proj1 (life_wakes _ _ _ _ (Full eq_refl))) D0 K l m r).
  - exists Y, (fun r => tc U *> [S0]^^(n+g) *> r). exact (conj O (proj2 (life_wakes _ _ _ _ (Full eq_refl)))).
  - destruct (Open eq_refl ltac:(unfold u; lia)) as (Y2 & O2 & R). eexists Y2, _. exact (conj O2 R).
  - destruct (Open eq_refl ltac:(unfold u; lia)) as (Y2 & O2 & R). eexists Y2, _. exact (conj O2 R).
  - intros l gg D0 L m r. rewrite O. exact (life_stack _ _ _ _ l gg D0 L m r (Full eq_refl)).
  - intros l gg D0 L m r. rewrite O. exact (life_stack _ _ _ _ l gg D0 L m r (Full eq_refl)).
Qed.
Definition frozen_contact s p u g n a :=
  let x := N.to_nat (g-n) in
  First s (fun r => fzB p ([S0]^^(N.to_nat g) *> r)) (fzcl p+N.to_nat g+6)
    (train Short u x) (tlenN (lin3e17_val.dtsN u)+(14+x)) a.
Lemma frozen_first t b s p g n a : let u:=train_size t p in
  charge p u n g -> prepared t b (6*Lp u) s a -> frozen_contact s p u g n a.
Proof.
  intros u (P & D & G & H) E. unfold frozen_contact.
  set (x := N.to_nat (g-n)).
  replace (N.to_nat g) with (N.to_nat n+x) by (unfold x;lia).
  refine (impact_first _ _ _ _ _ _ _ _ _ E (word_fzB p _) _ _).
  - pose proof (lin3d18_late.Lp_ge u).
    assert (p<=S u) by (unfold u;destruct t;cbn [train_size];lia). lia.
  - intros d B _. rewrite fzcl_eq in H.
    refine (word_impact t false tE p (fzr p) tE (N.to_nat n) x d _ (or_introl eq_refl) _ D (f_equal2 pair (eq_sym (fzr_eq p)) eq_refl) _ B (fun r => eq_refl)).
    + unfold u in P. destruct t; cbn [train_size] in P; lia.
    + cbn [closing tlen tc length]. fold u. lia.
Qed.
