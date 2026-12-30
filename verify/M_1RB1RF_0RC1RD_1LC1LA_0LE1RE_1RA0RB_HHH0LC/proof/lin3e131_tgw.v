From Coq Require Import List Arith NArith ZArith Bool Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import c2_to_c9_glue d18_to_d26_hand e15_to_e17_bval r_to_t_count e126_to_e402_gate e107_to_e472_return e111_conv_to_int e131_to_f79_base
  e17_to_e54_endl e51_to_e107_sweep e51_to_z07_low e54_to_e90_res e93_to_e191_boundary.
From L3 Require lin3k_phi lin3b1_jump lin3e82_word lin3e93_sweep lin3e105_skel lin3e126_frz2 lin3e131_frzt1.
Import ListNotations lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c1_entry lin3c2_coll lin3e90_dig lin3e88_dec lin3e126_frz2 lin3e126_foldz
  lin3b1_jump lin3e17_val lin3d25_train lin3e50_btrain lin3e51_wakef lin3e51_vbf lin3e51_sweepv
  lin3e82_word lin3e93_sweep lin3e93_frz lin3e105_skel lin3e107_frzv lin3e107_sweep lin3e107_cfold
  lin3e111_marg lin3e123_tg lin3e131_frzt1 lin3e131_frzv3 lin3zg_touch lin3f79_pot lin3f79_base.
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
  | FromV3 => forall l g D L m r, l<=1 -> 2<=g<=3 -> D<>[] ->
       CBr (base L m) (stk D) [] (tc (tailOf l) *> [S0]^^g *> obj r) -[tm]->*
       cfgR L m (enc (inc_head D ++ [l+g+2])) ([S0]^^N *> beh r)
  end.
Definition vacant t N := match t with
  | FromOdd => N-6 | FromEven | FromV1 => N-3 | _ => N end.

Lemma reaction_cost t Hd q I z m A B :
  Mg (sourceK t,Hd,q,I) m -> (BQ q<=m)%Z -> (A<=B+16*z+1000)%Z ->
  let s:=(sourceK t,Hd,q,I) in let a:=reaction t Hd q I z in
  (16*ivS a + A <= 16*ivS s + B + Phi a - Phi s)%Z.
Proof.
  intros M D C s a. pose proof (BQ_ge q). pose proof (p4_gt q).
  enough (16*ivS a+(16*z+1000)<=16*ivS s+Phi a-Phi s)%Z by lia.
  unfold a,s,reaction,contactValue. apply law_key.
  - destruct Hd,t; cbn [rho length isV nextK sourceK nextQ]; lia.
  - cbn [ivS szS]. destruct Hd as [|h [|d Hd]]; cbn [Mg zl] in *; [| |contradiction].
    + destruct t; lia.
    + destruct M as [Hh M]. destruct h as [|[|h]]; [| |lia]; destruct t; lia.
Qed.
Lemma mk2_bound q : 2<=q ->
 (0<=mk2Z (2*Z.of_nat q) (Z.of_nat q) /\ 0<=mk2Z (2*Z.of_nat q+1) (Z.of_nat q) /\
  4*(mk2Z (2*Z.of_nat q) (Z.of_nat q)+1)+32*Z.of_nat q+46<=BQ q /\
  4*(mk2Z (2*Z.of_nat q+1) (Z.of_nat q)+1)+32*Z.of_nat q+46<=BQ q)%Z.
Proof.
 intro H. unfold BQ. cbv zeta. polys q.
 set (z:=Z.of_nat q) in *.
 set (a:=(z*z)%Z). set (b:=(a*z)%Z). set (c:=(b*z)%Z).
 assert (A:(2*z<=a)%Z) by (unfold a;nia). assert (B:(2*a<=b)%Z) by (unfold b;nia).
 assert (C:(2*b<=c)%Z) by (unfold c;nia).
 assert (M:(64*c<=mvnZ (2*z) z)%Z).
 { replace (mvnZ (2*z) z) with (64*c+192*b+240*a+148*z+34)%Z
     by (unfold mvnZ,c,b,a;ring). lia. }
 assert (E1:(mk2Z (2*z) z=32*b+120*a+204*z+184)%Z) by (unfold mk2Z,b,a;ring).
 assert (E2:(mk2Z (2*z+1) z=32*b+152*a+296*z+290)%Z) by (unfold mk2Z,b,a;ring).
 rewrite E1,E2. repeat split;lia.
Qed.
Lemma mv3_le n q : 1<=n -> mv3 n q<=mvn n q.
Proof.
  intro H. unfold mv3,mvn. apply Nat.mul_le_mono_l.
  assert (q<=n*q) by nia. nia.
Qed.

(* The margin pays the polynomial bounds of the machine laws.
   When an output digit is present, identify it by its sign. *)
Ltac turn_end Run c :=
  split; [lia|]; split; [apply sst_eq; lia|]; intros l n r; cbv beta;
  try match goal with
    | EZ:forall r, _ r=fzV _ _ |- _ => rewrite EZ
    | EZ:forall r, _ r=[S1]^^7 *> _ |- _ => rewrite EZ
  end; apply Run.
Ltac turn_law L :=
  let T:=fresh in
  lazymatch goal with |- Lands _ _ _ _ ?W _ _ _ _ => pose proof (L W) as T end;
  feed T;
  lazymatch goal with
  | |- Lands _ _ _ _ _ _ _ _ (_, [ ?d ],_,_) =>
    destruct T as (h9 & Zc & j & c & H9 & A1 & A2 & A3 & A4 & A5 & Run);
    destruct (head_of Zc h9 _ A1 A2 H9 eq_refl) as [D0 D1];
    assert (h9=d) by (first [apply D0;lia|apply D1;lia|
      match d with if ?b then _ else _ =>
        destruct b eqn:?; [apply D0|apply D1];lin3e111_conv.props;lia end]);
    subst h9; exists [d], Zc,j,c;
    split; [intros ->; cbn [length] in *; lia|];
    split; [first [reflexivity|match d with if ?b then _ else _ => destruct b;reflexivity end]|]; turn_end Run c
  | |- Lands _ _ _ _ _ _ _ _ (_, [],_,_) =>
    destruct T as (Zc & j & c & A1 & A2 & A3 & A4 & A5 & Run);
    exists (@nil nat),Zc,j,c; split; [intros ->; cbn [length] in *; lia|]; split; [reflexivity|];
    turn_end Run c
  end.
Ltac turn_cases Hd M nilLaw hdLaw :=
  destruct Hd as [|h [|d Hd]]; cbn [Mg] in M; [| |contradiction];
  [cbn [hv zl length]; rewrite ?p4_eq in *; split; [lia|]; intros X HX LX EX EL; subst; turn_law nilLaw
  |destruct M as [Hh M]; destruct h as [|[|h]]; [| |lia];
   (cbn [hv zl length]; rewrite ?p4_eq in *; split; [lia|]; intros X HX LX EX EL; subst;
    lazymatch goal with |- Lands _ _ [?h] _ _ _ _ _ _ => turn_law (hdLaw h) end)].

Lemma impact_lands t Hd q I m N obj beh :
  2<=q -> accepts t (bres I) -> Mg (sourceK t,Hd,q,I) m -> (BQ q<=m)%Z ->
  (BQ q<=Z.of_nat N)%Z -> impact t (bres I) obj beh N ->
  LandsAll (sourceK t) (nextK t) Hd q I (vacant t N) obj beh (reaction t Hd q I (Z.of_nat N)).
Proof.
  intros Q A M B R T. destruct (mk2_bound q Q) as (_ & _ & K0 & K1').
  replace (2*Z.of_nat q)%Z with (Z.of_nat (2*q)) in K0 by lia.
  replace (2*Z.of_nat q+1)%Z with (Z.of_nat (2*q+1)) in K1' by lia.
  rewrite mk2_Z in K0,K1'.
  unfold LandsAll,reaction,contactValue,lval. unfold BQ in *. cbv zeta in *. polys q. nz.
  pose proof (lin3e105_skel.bres_lt I) as BI.
  destruct t; cbn [accepts sourceK impact nextK nextQ vacant] in *.
  - assert (mE (bres I) q <= mf q) by (destruct (bres I); [unfold mE,mf; nia|apply Nat.le_refl]).
    assert ((oE (bres I)<=4)%Z) by (destruct (bres I) as [|[|b]];cbn [oE];lia).
    assert (Bg:bres I<=3) by lia.
    turn_cases Hd M (touchE_nil (bres I) _ _ _ Bg T) (touchE_hd (bres I) _ _ _ Bg T).
  - destruct T as (Y & far & EZ & T).
    assert (exists c0, c0<=1 /\ bres I=1+2*c0) as (c0 & Hc & E)
      by (destruct A; [exists 0|exists 1];lia).
    assert (mE 1 q=mf q) by reflexivity. rewrite E.
    turn_cases Hd M (touch1_nil c0 _ _ _ _ Hc T) (touch1_hd c0 _ _ _ _ Hc T).
  - destruct T as (Y & far & EZ & T).
    assert (exists e, e<=1 /\ bres I=2*e) as (e & He & E)
      by (destruct A; [exists 0|exists 1];lia).
    rewrite E. turn_cases Hd M (frozen_t1_law_nilN e He _ _ _ _ T) (frozen_t1_law_hdN e He _ _ _ _ T).
  - destruct T as (Y & far & EZ & T). rewrite A.
    turn_cases Hd M (frozen_V_law_nilN _ _ _ _ T) (frozen_V_law_hdN _ _ _ _ T).
  - pose proof (mv3_le (2*q) q ltac:(lia)). pose proof (mv3_le (2*q-1) q ltac:(lia)). rewrite A.
    turn_cases Hd M (objV_g23_nil _ _ _ T 3) (objV_g23_hd _ _ _ T 3).
Qed.

(* The incoming margin determines the new register before we
   choose the object that caused this contact. *)
Definition prepared t b N s a :=
  exists Hd q I m, s=(sourceK t,Hd,q,I) /\ a=reaction t Hd q I (Z.of_nat N) /\
    2<=q /\ bokP b (bres I) /\ accepts t (bres I) /\ Mg (sourceK t,Hd,q,I) m /\
    (BQ q<=m /\ BQ q<=Z.of_nat N)%Z.
Lemma impact_first t b N s a obj beh Mo Mb :
  prepared t b N s a -> (forall r, obj r=Mo *> r) -> (forall r, beh r=Mb *> r) ->
  length Mo<=length Mb+16*N+1000 ->
  (forall d, d<4 -> bokP b d -> impact t d obj beh N) ->
  First s obj (length Mo) beh (length Mb) a.
Proof.
  intros (Hd & q & I & m & -> & -> & Q & J & A & M & B & R) O H C T. split.
  - exact (land_step _ _ _ _ _ _ _ _ _ _ _ O H (fun _ =>
      impact_lands t Hd q I m N _ _ Q A M B R (T _ (lin3e105_skel.bres_lt I) J))).
  - refine (reaction_cost t Hd q I _ m _ _ M B _). lia.
Qed.

(* Charge exactly the cells consumed by the wake. This count
   works for both train sizes and for nonstandard frozen words. *)
Definition charge p u n g :=
  1<=u /\ (u<p -> 2<=u) /\ (n<=g)%N /\ N.to_nat n+fzcl p=8*Lp u+4*p+12.
Lemma charge_long p g : bchk p g=true -> charge p p (bneed p) g.
Proof.
  intro C. destruct (bchk_ok _ _ C) as (P & G & _ & E). unfold charge. rewrite fzcl_eq. lia.
Qed.
Lemma charge_short p g : bchkV p g=true -> charge p (p-1) (bneedV p) g.
Proof.
  intro C. destruct (bchkV_ok _ _ C) as (P & G & _ & Y & EY & E & F).
  unfold charge. rewrite fzcl_eq,E. cbn [rl rtl] in *. lia.
Qed.
Lemma charge_G p g : bchkG p g=true -> charge p (p-1) (bneedG p) g.
Proof.
  intro C. destruct (bchkG_ok _ _ C) as (P & G & _ & Y & EY & E & F).
  unfold charge. rewrite fzcl_eq,E. cbn [rl rtl] in *. lia.
Qed.
Lemma frozen_cells p x : length (fzBL p x)=fzcl p+x+6.
Proof.
  unfold fzBL. rewrite !length_app,flat_len,!lpow_length,fzcl_eq. cbn [length rl rtl]. lia.
Qed.
Definition frozen_contact s p u g n a :=
  let x := N.to_nat (g-n) in
  First s (fun r => fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g)))
    (fun r => trainR (List.map N.to_nat (dtsN u)) (Db *> [S0]^^x *> r)) (length (fbL u x)) a.
Lemma frozen_first t b s p g n a : let u:=train_size t p in
  charge p u n g -> prepared t b (6*Lp u) s a -> frozen_contact s p u g n a.
Proof.
  intros u (P & D & G & H) E. unfold frozen_contact. rewrite dts_dtsN.
  set (x := N.to_nat (g-n)).
  replace (N.to_nat g) with (N.to_nat n+x) by (unfold x;lia).
  refine (impact_first _ _ _ _ _ _ _ _ _ E (fzB_L p _) (fbehind_L u x) _ _).
  - rewrite frozen_cells,fbL_len. pose proof (lin3e51_blife.Lp_ge u).
    assert (p<=S u) by (unfold u;destruct t;cbn [train_size];lia). lia.
  - intros d B _. rewrite fzcl_eq in H. unfold u in *.
    destruct t; cbn [train_size] in *.
    1: exact (touch_wakes d _ _ _ _ ltac:(lia) (frozen_wakes p _ x P H)).
    1: {exists (fzr p),(fun r => [S0]^^(N.to_nat n+x) *> r).
      split; [reflexivity|exact (frozen_dies p _ x P H)]. }
    3: exact (v3_stack p P _ x H).
    all: destruct (fzr_split p ltac:(lia)) as (Y & EY & EF);
      exists Y,(fun r => [S0]^^(N.to_nat n+x) *> r); split;
      [intro r; unfold fzB,fzV; rewrite EF; reflexivity|].
    all: apply (wake_touch (p-1) _ ltac:(lia) EY); rewrite EF in H; cbn [rl rtl] in *; lia.
Qed.
Lemma bchk_fz p g2 : fzOK p -> 1 <= p -> (bneed p <= g2)%N -> bchk p g2 = true.
Proof. intros HO Hp Hg. unfold fzOK in HO. unfold bchk. rewrite HO, Nat.eqb_refl. apply andb_true_iff; split; [apply andb_true_iff; split; [apply Nat.leb_le; lia|reflexivity]|apply N.leb_le; lia]. Qed.
