(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e107_to_e472_return e111_conv_to_int e112_to_e216_room e122_to_i44_rear e126_to_e402_gate e131_to_f79_base e134_to_i06_rear
 e17_to_e54_endl e331_to_e709_stage e35_to_e702_origin e450_to_xw2_fold e478_to_e478_gen e51_to_e107_sweep e93_to_e191_boundary e98_frz0_to_wake
 v07_to_xw2_touch w58_to_xw2_room c3_to_d16_seeds e556_to_i44_tape.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xw8_fold.
(* The two sides have the same tape after the first blank. On the top
   rung that blank is X itself. Lower down it is the first ordinary gap. *)
Import lin3b1_jump lin3e51_wakef lin3e107_cfold lin3e98_frz0 lin3v07_zero lin3w58_life lin3w58_desc lin3xt6_core lin3xs8_lad lin3xs8_ladfold
 lin3xw2_touch lin3xw2_tail lin3xw2_fold lin3xw2_room lin3e51_vbf.
Definition firstGap top w (e:N) : N :=
  if Nat.eqb w top then (3*e+20)%N else (6*LpN top)%N.
Definition lastGap p w (e:N) : N := (6*LpN (p+1)-8*LpN w-2*e-20)%N.
Import lin3e131_frzt1 lin3e131_tgw.
Definition firstB (b:bool) s z a := prepared (if b then FromEven else FromE) 0 (N.to_nat z) s a.

(* The cost of the older word cancels, leaving the cells of the
   descent and the last marker. This estimate applies on both sides. *)
Lemma rung_cells p w i e g1 g ms :
  w+i<=p<=w+i+1 -> 2<=w -> bandR w (N.to_nat e) ->
  N.to_nat g1 + fzcl p = E w (N.to_nat e) i + 4*p + 12 ->
  (fzcl p+N.to_nat g1+6) + (fzcl (p+1)+(Nfz (p+1)+N.to_nat g)+6) <=
  tailC ms w (bnE w+lastGap p w e) (p+1) g + 16*lfst w (N.to_nat e) i + 1000.
Proof.
  intros W Hw (_ & B) F.
  unfold tailC. rewrite (word_cells (p+1) _ ltac:(lia)).
  pose proof (frz_room0 w) as H. rewrite <- fzcl_eq in H.
  pose proof (grow_i w Hw i) as L. pose proof (lin3d18_late.Lp_ge (w+i)) as T.
  unfold lastGap,bnE. rewrite !LpN_eq. unfold E in F.
  destruct i as [|j]; cbn [lfst]; [rewrite Nat.add_0_r in *|]; lia.
Qed.

Lemma rung_first b s p w g1 g2 a :
  let top := topB b p in let i:=top-w in
  let e := (g1+8*LpN w-needB b p)%N in let g:=(g2-bnE (p+1))%N in
  let ms := rung_marks w i (3*e+20) in let Y:=(bnE w+lastGap p w e)%N in
  holdsB b p w g1 -> (bnE (p+1)<=g2)%N -> firstB b s (firstGap top w e) a ->
  lin3f79_base.First s (ladO p g1 g2) (ladL p g1 g2)
    (tailO ms w Y (p+1) g) (tailC ms w Y (p+1) g) a.
Proof.
  intros top i e g ms Y ((Hw & Hp) & B & Eg) CG HV. fold top in Hp. fold e in B,Eg.
  assert (T:w+i=top) by (unfold i;lia).
  assert (W:w+i<=p<=w+i+1) by (rewrite T;unfold top,topB;destruct b;lia).
  assert (F:N.to_nat g1 + fzcl p = E w (N.to_nat e) i + 4*p + 12).
  { pose proof (need_cells b p ltac:(lia)) as N0. pose proof (LpN_eq w).
    pose proof (grow_i w Hw i). unfold E. fold top in N0. rewrite <- T in N0. lia. }
  assert (EX:N.to_nat (firstGap top w e) = lfst w (N.to_nat e) i).
  { unfold firstGap. destruct i as [|j] eqn:I; cbn [lfst].
    - rewrite (proj2 (Nat.eqb_eq w top) ltac:(lia)). lia.
    - rewrite (proj2 (Nat.eqb_neq w top) ltac:(lia)),T,LpN_eq. lia. }
  assert (G2:N.to_nat g2=Nfz (p+1)+N.to_nat g) by (unfold g,bnE in *;lia).
  assert (EB:forall r, lnxt w (p+1) (N.to_nat e) (N.to_nat g) i r = tailO ms w Y (p+1) g r).
  { intro r. exact (rung_behind _ _ _ _ _ _ _ (rung_Y p w e ltac:(lia) B)). }
  refine (impact_first _ _ _ _ _ _ _ _ _ HV (word_app _ _ _ _ (word_fzB p _) (word_fzB (p+1) _)) _ _).
  { rewrite EX. unfold ladL. rewrite G2. exact (rung_cells _ _ _ _ _ _ _ W Hw B F). }
  intros d _ J0. assert (d=0) by (unfold lin3e105_skel.bokP in J0;lia). subst d.
  destruct b.
  - destruct (fzr_split p ltac:(lia)) as (A & EA & EF).
    exists A,(fun r=>[S0]^^(N.to_nat g1) *> fzB (p+1) ([S0]^^(N.to_nat g2) *> r)). split.
    + intro r. unfold ladO,fzB,lin3e107_frzv.fzV. rewrite EF. reflexivity.
    + intros D K l n r HS. rewrite EX, <-EB, G2.
      refine (touchK w (p+1) _ _ i A Hw B ltac:(lia) _ _ _ D K l n r HS).
      * rewrite T. exact EA.
      * rewrite fzcl_eq,EF in F. cbn [rl rtl] in F |- *. unfold top,topB in T. lia.
  - apply touch_0.
    intros D K l n r HS. rewrite EX, <-EB. unfold ladO. rewrite G2.
    refine (touchL w (p+1) _ _ i (fzr p) Hw B ltac:(lia) _ _ _ D K l n r HS).
    + rewrite T. apply fzr_eq.
    + rewrite fzcl_eq in F. unfold top,topB in T. lia.
Qed.
End lin3xw8_fold.

Module lin3xw8_marg.
(* Reading a rung on either side. *)
(* The first gap is either the marker X or the ordinary gap at the top.
   Refreezing leaves an even gap R of at least 6 Lp(p-1). *)
Import lin3e714_step lin3e126_read lin3f79_train lin3b1_jump lin3e105_skel lin3e111_marg lin3e123_tg lin3e714_reserve lin3e714_train lin3e93_sweep
 lin3f27_link lin3v07_zero lin3w58_desc lin3xs8_ladcell lin3xs8_ladfold lin3xw2_tail lin3xw2_fold lin3xw2_room lin3xw8_fold.
Local Opaque BQ p4.
Lemma rung_bounds P p w z e :
  128<=P -> p+1<=P -> 2<=w<=z -> z<=p -> bandR w (N.to_nat e) ->
  let R := lastGap p w e in
  (Z.of_N (3*e+20)+40<=32*p4 P /\
   Z.of_N (6*LpN w)<=Z.of_N (6*LpN z) /\ Z.of_N (6*LpN z)+40<=32*p4 P /\
   Z.of_N (6*LpN w)+40<=32*p4 P /\
   Z.of_N (6*LpN (p-1))<=Z.of_N R<=64*p4 P)%Z /\
  (rN R=0 \/ rN R=2).
Proof.
  intros L J W ZP (_ & B) R. pose proof (big_price P L) as A.
  assert (six:forall i,i<=P -> (Z.of_N (6*LpN i)<=8*p4 P)%Z).
  { intros i I. pose proof (lin3e35_hcr.pow4_L i) as E. rewrite <-p4_eq,lin3e93_sweep.fourS in E.
    pose proof (lin3e216_room.compare_p4 i P I). lia. }
  pose proof (six w ltac:(lia)) as Sw. pose proof (six z ltac:(lia)) as Sz.
  pose proof (six (p+1) J) as Sp.
  pose proof (lin3xs8_lad.grow_i w (proj1 W) (p-w)) as Lw.
  replace (w+(p-w)) with p in Lw by lia.
  assert (Lp1:lin3k_phi.Lp (p+1)=4*lin3k_phi.Lp p+1) by (replace (p+1) with (S p) by lia;reflexivity).
  assert (Lp0:lin3k_phi.Lp p=4*lin3k_phi.Lp (p-1)+1) by (replace p with (S (p-1)) at 1 by lia;reflexivity).
  pose proof (lin3xs8_lad.grow_i w (proj1 W) (z-w)) as Lz.
  replace (w+(z-w)) with z in Lz by lia.
  split; [|unfold R,lastGap,rN;lia].
  unfold R,lastGap. rewrite !LpN_eq in *. lia.
Qed.
Import lin3e131_frzt1 lin3e734_hold.
(* Reading the final marker consumes residue 1 or 2. Its own residue is
   irrelevant because the next frozen word accepts all four. *)
Lemma ladder_markers r P h w X0 i :
  (1<=r)%Z -> 128<=P -> (Z.of_N X0<=64*p4 P)%Z ->
  forall q c a, w+S i<=P -> c=1 \/ c=2 -> margin r (p4 P) KE h q c a ->
  exists b, Train a (hsL w i++[X0]) b /\ margin r (p4 P) KE h (q+S i) (rN X0) b.
Proof.
  intros R L U q c a W C H.
  assert (F:forall n,n<=i -> Forall (fun g=>(4<=Z.of_N g<=64*p4 P)%Z /\ rN g=2) (hsL w n) /\ length (hsL w n)=n).
  { induction n as [|n IH];intro N;cbn [hsL length];[split;[constructor|reflexivity]|].
    destruct (IH ltac:(lia)) as (A & B). split;[|now rewrite B]. constructor;[|exact A].
    split;[apply lin3e707_train.six_bound;lia|exact (lin3e111_int.six_res _)]. }
  destruct (F i (le_n _)) as (A & B).
  destruct (pays_two KE (hsL w i) ltac:(discriminate) (Forall_impl _ (fun g H=>conj (proj1 (proj1 H)) (proj2 H)) A) q) as (P1 & E1).
  assert (Py:pays KE c q (hsL w i++[X0])).
  { apply pays_app.
    - destruct (hsL w i) as [|g gs];[exact I|]. split;[|exact (proj2 P1)]. destruct C;subst c;exact (N2Z.is_nonneg _).
    - split;[|exact I]. destruct i as [|n];[cbn [hsL endRes];destruct C;subst c;exact (N2Z.is_nonneg _)|].
      cbn [hsL endRes] in *. rewrite E1. exact (N2Z.is_nonneg _). }
  destruct (train_margin r (p4 P) KE h (hsL w i++[X0]) R (big_price _ L) ltac:(discriminate)) with (q:=q) (b:=c) (s:=a) as (d & T & M);[|exact Py|exact H|].
  - apply Forall_app. split;[exact (Forall_impl _ (fun g H=>proj2 (proj1 H)) A)|constructor;[exact U|constructor]].
  - exists d. split;[exact T|]. rewrite endRes_snoc,length_app,B in M. cbn [length] in M.
    rewrite Nat.add_1_r in M. exact M.
Qed.

(* Both ladders are identical after the first contact. If the word is
   encountered immediately, even the first residue is unrestricted. *)
Theorem tail_wordR r P w h q c a X0 i R Pw g :
  (1<=r)%Z -> 128<=P -> 1<=w -> w+i<=P -> 1<=Pw<=P ->
  (1<=i -> c=1 \/ c=2) ->
  (Z.of_N X0<=64*p4 P)%Z -> (BQ (q+i)<=Z.of_N (6*LpN w))%Z -> (Z.of_N (6*LpN w)+40<=32*p4 P)%Z ->
  (BQ (q+i+h+w)<=Z.of_N R<=64*p4 P)%Z -> (rN R=0 \/ rN R=2) ->
  (BQ (q+i+h+w+2+Pw)<=Z.of_N g<=64*p4 P)%Z ->
  margin r (p4 P) KE h q c a ->
  exists t,lin3f79_base.StepOKL a (tailO (rung_marks w i X0) w (bnE w+R) Pw g) (tailC (rung_marks w i X0) w (bnE w+R) Pw g) t /\
    margin r (p4 P) KV (1-h) (q+i+h+w+Pw+5) (rN g) t.
Proof.
  intros R0 L W WI PW C SX B1 S2 B3 R4 B5 H. pose proof (big_price _ L) as X.
  assert (T:exists b c0,Train a (rung_marks w i X0) b /\ margin r (p4 P) KE h (q+i) c0 b).
  { destruct i as [|i].
    - exists a,c. rewrite Nat.add_0_r. exact (conj (train_nil a) H).
    - destruct (ladder_markers r P h w X0 i R0 L SX q c a WI (C ltac:(lia)) H) as (b & M).
      exists b,(rN X0). exact M. }
  destruct T as (b & c0 & Eb & Mb).
  assert (G:(bnE w+R-bnE w)%N=R) by lia.
  destruct (lin3v04_frozen.read_frozen r r P (p4 P) lin3e131_frzt1.FromE h (q+i) c0 w b (bnE w+R)%N (bnE w) R0 R0 L X
    ltac:(cbn;lia) B1 S2 (N2Z.is_nonneg _) (bnE_charge w (bnE w+R)%N ltac:(lia) ltac:(lia)) ltac:(rewrite G;exact B3) (fun _ _=>I) (fun _ _ _ H=>H) Mb)
    as (u & Eu & Hu).
  unfold lin3v04_frozen.leaveQ in Hu. cbn [lin3v04_frozen.leaveK lin3e131_frzt1.nextH lin3e131_frzt1.nextQ lin3e131_frzt1.train_size] in Hu.
  rewrite G in Hu.
  pose proof (proj1 (lin3e707_train.six_bound (Pw-1) P ltac:(lia))) as Low.
  destruct (pay_train r P K1 (1-h) (q+i+h+w+2) (rN R) u Pw R0 L ltac:(discriminate)
    ltac:(lia) ltac:(destruct R4 as [->| ->];cbn [mkGc];lia) Hu) as (v & Ev & Hv).
  destruct (end_K1 r _ (1-h) (q+i+h+w+2+Pw) v g R0 X B5 Hv) as (t & Et & Ht).
  exists t. split.
  - exact (tail_read _ _ _ _ _ _ _ _ _ _ Eb Eu Ev Et).
  - replace (q+i+h+w+Pw+5) with (q+i+h+w+2+Pw+3) by lia. exact Ht.
Qed.

(* The side determines only the first contact. In both cases the head
   digit is then 1-x and the size one more than the width. *)
Lemma enter_rung (b:bool) r X x v s top w e :
  let z := firstGap top w e in
  x<=1 -> (1<=r)%Z -> (256<=X)%Z ->
  (forall q,v<=q<=v+1 -> (BQ q<=Z.of_N z)%Z) -> (Z.of_N z+40<=32*X)%Z ->
  frontAt x r X (if b then F1 else FE) v 0 s ->
  exists a c, firstB b s z a /\ (1<=top-w -> c=1 \/ c=2) /\
    margin r X KE (1-x) (v+1) c a.
Proof.
  intros z Hx R A L U H.
  assert (Bz:(BQ (lag (if b then F1 else FE) x+v)<=Z.of_N z)%Z) by (apply L;clear - Hx;destruct b;cbn [lag];lia).
  set (c := rN (if b then z+3 else z)).
  destruct (contact_margin r X (if b then FromEven else FromE) (if b then 1-x else x) (lag (if b then F1 else FE) x+v) 0 s (N.to_nat z) c R A
    ltac:(destruct b;exact H) ltac:(lia) ltac:(destruct b;cbn [sourceK isV];lia)
    ltac:(clear H;unfold c,contactResidue,bokP,bres,rN,contactValue;destruct b;cbn [accepts contact turn more plus];
      rewrite ?lin3e126_read.p4_1;intuition lia)) as (a & E & M & _).
  exists a,c. split;[destruct b;exact E|]. split.
  - intro W. unfold c,rN,z,firstGap. rewrite (proj2 (Nat.eqb_neq w top) ltac:(lia)).
    destruct b;[left;rewrite N.Div0.add_mod|right];rewrite N.Div0.mul_mod,LpN_m4;reflexivity.
  - replace (v+1) with (if b then S (0+v) else 1-x+v+x) by (destruct b;lia). destruct b;exact M.
Qed.

(* The only floor needed on the intermediate marker is at the top,
   where that marker itself is the first gap. *)
Theorem ladder_step b M r P p w x v s g1 g2 :
  let top:=topB b p in let e:=(g1+8*LpN w-needB b p)%N in
  x<=1 -> (1<=r)%Z -> 128<=P -> p+1<=P ->
  holdsB b p w g1 -> (bnE (p+1)<=g2)%N ->
  (forall j, v<=j<=v+2*p+5 -> (BQ j<=M)%Z) ->
  (M<=Z.of_N (6*LpN (p-1)))%Z -> (M<=Z.of_N (6*LpN w))%Z ->
  (w=top -> (M<=Z.of_N e)%Z) ->
  (M<=Z.of_N (g2-bnE (p+1))<=64*p4 P)%Z ->
  frontAt x r (p4 P) (if b then F1 else FE) v 0 s ->
  exists a,lin3i03_meter.StepM s (ladO p g1 g2) (ladL p g1 g2) a /\
    frontAt x r (p4 P) FV (v+top+p+6) (rN (g2-bnE (p+1))) a.
Proof.
  intros top e Hx R0 L J CB CG Cost Low Wh Eb Bg H. pose proof (big_price _ L) as X.
  pose proof CB as (W & B & _). fold top in W. fold e in B.
  assert (T:top<=p) by (unfold top,topB;destruct b;lia).
  destruct (rung_bounds P p w top e L J W T B)
    as ((S1 & Sz & S2 & S3 & S4) & RR).
  assert (Z0:((forall q:nat,(v<=q<=v+1)%nat -> BQ q<=Z.of_N (firstGap top w e)) /\ Z.of_N (firstGap top w e)+40<=32*p4 P)%Z).
  { assert (C0:forall q,v<=q<=v+1 -> (BQ q<=M)%Z) by (intros;apply Cost;lia). unfold firstGap.
    destruct (Nat.eqb w top) eqn:D;(split;[intros q Hq;specialize (C0 q Hq)|]);
      [apply Nat.eqb_eq in D;specialize (Eb D)| | |];lia. }
  destruct (enter_rung b r _ x v s top w e Hx R0 X (proj1 Z0) (proj2 Z0) H)
    as (a & c & Ea & C & Ma).
  destruct (tail_wordR r P w (1-x) (v+1) c a (3*e+20)%N (top-w) (lastGap p w e)
    (p+1) (g2-bnE (p+1))%N R0 L ltac:(lia) ltac:(lia) ltac:(lia) C
    ltac:(lia) ltac:(eapply Z.le_trans;[apply Cost;lia|exact Wh]) S3
    ltac:(split;[eapply Z.le_trans;[apply Cost;lia|lia]|exact (proj2 S4)]) RR
    ltac:(split;[eapply Z.le_trans;[apply Cost;lia|exact (proj1 Bg)]|exact (proj2 Bg)]) Ma)
    as (t & Et & Mt).
  exists t. split.
  - exact (lin3f79_base.first_join _ _ _ _ _ _ _ (rung_first _ _ _ _ _ _ _ CB CG Ea)
      Et).
  - replace (1-(1-x)) with x in Mt by lia. unfold frontAt. cbn [lag].
    replace (2-x+(v+top+p+6)) with (v+1+(top-w)+(1-x)+w+(p+1)+5) by lia. exact Mt.
Qed.
End lin3xw8_marg.
