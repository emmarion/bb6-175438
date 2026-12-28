(* 3 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import d0_to_e18_cycle d25_to_s5_absorb e0_to_e0_fastphi e107_to_e472_return e111_conv_to_int e112_to_e216_room e122_to_i44_rear
 e126_to_e402_gate e131_to_f79_base e134_to_i06_rear e15_to_e17_bval e17_to_e54_endl e210_to_e690_price e221_to_e308_gate e331_to_e709_stage
 e35_to_e702_origin e450_to_xw2_fold e478_to_e478_gen e51_to_e107_sweep e724_to_xv5_poly e741_to_v07_marg e77_to_e98_inst e93_to_e191_boundary
 e98_frz0_to_wake f10_to_f10_stage r_to_t_count v07_to_xw2_touch w58_to_xw2_room.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xw8_fold.
(* The two sides have the same tape after the first blank. On the top
   rung that blank is X itself. Lower down it is the first ordinary gap. *)
Import lin3t_round lin3e82_tok lin3r_rules lin3b1_jump lin3e51_wakef lin3e107_cfold lin3e98_frz0 lin3e93_sweep lin3v07_zero lin3w58_life lin3w58_desc
 lin3xt6_core lin3xs8_lad lin3xs8_ladfold lin3xw2_touch lin3xw2_tail lin3xw2_fold lin3xw2_room lin3e51_vbf lin3e126_foldz.
Definition firstGap top w (e:N) : N :=
  if Nat.eqb w top then (3*e+20)%N else (6*LpN top)%N.
Definition lastGap p w (e:N) : N := (6*LpN (p+1)-8*LpN w-2*e-20)%N.
Definition firstB (b:bool) := if b then wakeK else vfst.

(* The cost of the older word cancels, leaving the cells of the
   descent and the last marker. This estimate applies on both sides. *)
Lemma rung_cells p w i e g1 g ms :
  w+i<=p<=w+i+1 -> 2<=w -> bandR w (N.to_nat e) ->
  N.to_nat g1 + fzcl p = E w (N.to_nat e) i + 4*p + 12 ->
  length (fzBL p (N.to_nat g1)) + length (fzBL (p+1) (Nfz (p+1)+N.to_nat g)) <=
  tailC ms w (bnE w+lastGap p w e) (p+1) g + 16*lfst w (N.to_nat e) i + 1000.
Proof.
  intros W Hw (_ & B) F.
  assert (C:forall u x, length (fzBL u x)=fzcl u+x+6).
  { intros. unfold fzBL. rewrite !length_app,flat_len,!lpow_length,fzcl_eq.
    cbn [length rl rtl]. lia. }
  unfold tailC. rewrite (word_cells (p+1) _ ltac:(lia)), !C.
  pose proof (frz_room0 w) as H. rewrite <- fzcl_eq in H.
  pose proof (grow_i w Hw i) as L. pose proof (lin3e51_blife.Lp_ge (w+i)) as T.
  unfold lastGap,bnE. rewrite !LpN_eq. unfold E in F.
  destruct i as [|j]; cbn [lfst]; [rewrite Nat.add_0_r in *|]; lia.
Qed.

Lemma rung_first b s p w g1 g2 a :
  let top := topB b p in let i:=top-w in
  let e := (g1+8*LpN w-needB b p)%N in let g:=(g2-bnE (p+1))%N in
  let ms := rung_marks w i (3*e+20) in let Y:=(bnE w+lastGap p w e)%N in
  holdsB b p w g1 -> (bnE (p+1)<=g2)%N -> firstB b s (firstGap top w e)=Some a ->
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
  destruct (tailO_list ms w Y (p+1) g) as (Mb & EM & LB).
  set (Mo:=fzBL p (N.to_nat g1)++fzBL (p+1) (N.to_nat g2)).
  assert (EO:forall r,ladO p g1 g2 r=Mo *> r).
  { intro r. unfold ladO,Mo. rewrite Str_app_assoc, <- !fzB_L. reflexivity. }
  assert (LO:ladL p g1 g2=length Mo) by (unfold ladL,Mo;rewrite length_app;reflexivity).
  assert (Cost:length Mo <= length Mb + 16*N.to_nat (firstGap top w e)+1000).
  { rewrite EX,LB. unfold Mo. rewrite length_app,G2. exact (rung_cells _ _ _ _ _ _ _ W Hw B F). }
  rewrite LO, <-LB. destruct b.
  - destruct (fzr_split p ltac:(lia)) as (A & EA & EF).
    refine (wakeK_first s _ A (fun r=>[S0]^^(N.to_nat g1) *> fzB (p+1) ([S0]^^(N.to_nat g2) *> r))
      _ _ Mo Mb a EO EM _ _ Cost HV).
    + intro r. unfold ladO,fzB,lin3e107_frzv.fzV. rewrite EF. reflexivity.
    + intros D K l n r HS. rewrite EX, <-EB, G2.
      refine (touchK w (p+1) _ _ i A Hw B ltac:(lia) _ _ _ D K l n r HS).
      * rewrite T. exact EA.
      * rewrite fzcl_eq,EF in F. cbn [rl rtl] in F |- *. unfold top,topB in T. lia.
  - refine (vfst_first s _ _ _ Mo Mb a EO EM _ Cost HV).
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
Import lin3r_rules lin3b1_jump lin3e105_skel lin3e111_marg lin3e123_tg lin3e714_reserve lin3e714_train lin3e93_sweep lin3f10_guard lin3v04_frozen lin3v07_zero
 lin3v07_marg lin3w58_desc lin3xs8_ladcell lin3xs8_ladfold lin3xw2_tail lin3xw2_fold lin3xw2_room lin3xw8_fold.
Local Opaque BQ p4 vtrain.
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
  { intros i I. pose proof (lin3e35_hcr.pow4_L i) as E. rewrite <-p4_eq,p4S' in E.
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
(* With incoming residue zero the outgoing residue is just the
   first gap modulo four. *)
Lemma first_kR r X x q s room :
  (1<=r)%Z -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N room)%Z ->
  (Z.of_N room+40<=32*X)%Z -> margin r X KE x q 0 s ->
  exists a,vfst s room=Some a /\ margin r X KE (1-x) (q+x) (rN room) a.
Proof.
  intros R A Q L U F.
  assert (C:forall Iv, bokP 0 (bres Iv) -> bokP (rN room) (bres (-2*Iv-Z.of_N room))).
  { intros Iv H. unfold bokP,bres,rN in *. lia. }
  destruct (contact_margin r X x q 0 s room _ R A Q L U F C) as (a & E & M).
  exists a. split; [|exact M]. destruct s as [[[k Hd] y] Iv].
  destruct F as [(_ & _ & _ & J) _]. assert (B:bres Iv=0) by (unfold bokP in J;lia).
  unfold vfst. rewrite B. exact E.
Qed.
(* Reading the final marker consumes residue 1 or 2. Its own residue is
   irrelevant because the next frozen word accepts all four. *)
Local Transparent vtrain.
Lemma ladder_markers r P h w X0 i :
  rOK r -> 128<=P -> (Z.of_N X0<=64*p4 P)%Z ->
  forall q c a, w+S i<=P -> 64<=q -> c=1 \/ c=2 -> margin r (p4 P) KE h q c a ->
  exists b, vtrain a (hsL w i++[X0])=Some b /\ margin r (p4 P) KE h (q+S i) (rN X0) b.
Proof.
  intros R L U. pose proof (big_price _ L) as X.
  induction i as [|i IH]; intros q c a W Q C H.
  - destruct (marker_r r _ KE h q c a X0 R X Q ltac:(discriminate) H
      ltac:(destruct C as [->| ->];exact (N2Z.is_nonneg _)) U) as (b & E & M).
    exists b. rewrite Nat.add_1_r. split; [cbn [hsL app vtrain];rewrite E;reflexivity|exact M].
  - set (j:=w+S i).
    destruct (marker_r r _ KE h q c a (6*lin3e0_fastphi.LpF j)%N R X Q ltac:(discriminate) H
      ltac:(destruct C as [->| ->];exact (N2Z.is_nonneg _))
      (proj2 (lin3e707_train.six_bound j P ltac:(unfold j;lia)))) as (u & E & M).
    rewrite lin3e111_int.six_res in M.
    destruct (IH (S q) 2 u ltac:(lia) ltac:(lia) (or_intror eq_refl) M) as (b & Eb & Mb).
    exists b. split; [cbn [hsL app vtrain];fold j;rewrite E;exact Eb|].
    replace (q+S (S i)) with (S q+S i) by lia. exact Mb.
Qed.

(* Both ladders are identical after the first contact. If the word is
   encountered immediately, even the first residue is unrestricted. *)
Theorem tail_wordR r P w h q c a X0 i R Pw g :
  rOK r -> 128<=P -> 1<=w -> w+i<=P -> 1<=Pw<=P -> 64<=q ->
  (1<=i -> c=1 \/ c=2) ->
  (Z.of_N X0<=64*p4 P)%Z -> (BQ (q+i)<=Z.of_N (6*LpN w))%Z -> (Z.of_N (6*LpN w)+40<=32*p4 P)%Z ->
  (BQ (q+i+h+w)<=Z.of_N R<=64*p4 P)%Z -> (rN R=0 \/ rN R=2) ->
  (BQ (q+i+h+w+2+Pw)<=Z.of_N g<=64*p4 P)%Z ->
  margin r (p4 P) KE h q c a ->
  exists t,vtl a (rung_marks w i X0) w (bnE w+R) Pw g=Some t /\
    margin r (p4 P) KV (1-h) (q+i+h+w+Pw+5) (rN g) t.
Proof.
  intros R0 L W WI PW Q C SX B1 S2 B3 R4 B5 H. pose proof (big_price _ L) as X.
  assert (T:exists b c0,vtrain a (rung_marks w i X0)=Some b /\ margin r (p4 P) KE h (q+i) c0 b).
  { destruct i as [|i].
    - exists a,c. rewrite Nat.add_0_r. split;[reflexivity|exact H].
    - destruct (ladder_markers r P h w X0 i R0 L SX q c a WI Q (C ltac:(lia)) H) as (b & M).
      exists b,(rN X0). exact M. }
  destruct T as (b & c0 & Eb & Mb).
  assert (G:(bnE w+R-bnE w)%N=R) by lia.
  destruct (frozen_margin r P h (q+i) c0 b w (bnE w+R)%N (proj1 R0) L
    ltac:(lia) ltac:(lia) B1 S2 ltac:(lia) ltac:(rewrite G;exact B3) Mb) as (u & Eu & Hu).
  rewrite G in Hu.
  pose proof (proj1 (lin3e707_train.six_bound (Pw-1) P ltac:(lia))) as Low.
  destruct (pay_train r P K1 (1-h) (q+i+h+w+2) (rN R) u Pw (proj1 R0) L ltac:(discriminate)
    ltac:(lia) ltac:(lia) ltac:(destruct R4 as [->| ->];cbn [mkGc];lia) Hu) as (v & Ev & Hv).
  destruct (end_false_k r _ (1-h) (q+i+h+w+2+Pw) v g R0 X ltac:(lia) B5 Hv) as (t & Et & Ht).
  exists t. split.
  - unfold vtl. rewrite Eb,Eu,Ev. exact Et.
  - replace (q+i+h+w+Pw+5) with (q+i+h+w+2+Pw+3) by lia. exact Ht.
Qed.

(* The side determines only the first contact. In both cases the
   head count just after it is 1-x and the final head count is x. *)
Lemma enter_rung (b:bool) r X x q s top w e :
  let z := firstGap top w e in
  (1<=r)%Z -> (64<=X)%Z -> 64<=q ->
  (BQ q<=Z.of_N z)%Z -> (Z.of_N z+40<=32*X)%Z ->
  (if b then margin r X K1 (1-x) q 0 s else margin r X KE x q 0 s) ->
  exists a c, firstB b s z=Some a /\ (1<=top-w -> c=1 \/ c=2) /\
    margin r X KE (1-x) (q+(if b then 1 else x)) c a.
Proof.
  intros z R A Q L U H.
  assert (D:1<=top-w -> z=(6*LpN top)%N).
  { intro W. unfold z,firstGap. rewrite (proj2 (Nat.eqb_neq w top) ltac:(lia)). reflexivity. }
  destruct b.
  - destruct (wake_margin r X _ q 0 s z R A Q L U (or_introl eq_refl) H) as (a & E & M).
    exists a,(rN (z+3)). rewrite Nat.add_1_r. split;[exact E|]. split;[|exact M].
    intro W. rewrite (D W). left. apply wake_six.
  - destruct (first_kR r X x q s z R A Q L U H) as (a & E & M).
    exists a,(rN z). split;[exact E|]. split;[|exact M].
    intro W. rewrite (D W). right. unfold rN. rewrite N.Div0.mul_mod,LpN_m4. reflexivity.
Qed.

(* The only floor needed on the intermediate marker is at the top,
   where that marker itself is the first gap. *)
Theorem ladder_step b M r P p w x q s g1 g2 :
  let top:=topB b p in let e:=(g1+8*LpN w-needB b p)%N in
  x<=1 -> rOK r -> 128<=P -> p+1<=P -> 64<=q ->
  holdsB b p w g1 -> (bnE (p+1)<=g2)%N ->
  (forall j, q<=j<=q+2*p+4 -> (BQ j<=M)%Z) ->
  (M<=Z.of_N (6*LpN (p-1)))%Z -> (M<=Z.of_N (6*LpN w))%Z ->
  (w=top -> (M<=Z.of_N e)%Z) ->
  (M<=Z.of_N (g2-bnE (p+1))<=64*p4 P)%Z ->
  (if b then margin r (p4 P) K1 (1-x) q 0 s else margin r (p4 P) KE x q 0 s) ->
  exists a,lin3i03_meter.StepM s (ladO p g1 g2) (ladL p g1 g2) a /\
    margin r (p4 P) KV x (q+2*p+6+(if b then 1-x else 1)) (rN (g2-bnE (p+1))) a.
Proof.
  intros top e Hx R0 L J Q CB CG Cost Low Wh Eb Bg H. pose proof (big_price _ L) as X.
  pose proof CB as (W & B & _). fold top in W. fold e in B.
  assert (T:top<=p) by (unfold top,topB;destruct b;lia).
  destruct (rung_bounds P p w top e L J W T B)
    as ((S1 & Sz & S2 & S3 & S4) & RR).
  assert (Z0:(BQ q<=Z.of_N (firstGap top w e) /\ Z.of_N (firstGap top w e)+40<=32*p4 P)%Z).
  { pose proof (Cost q ltac:(lia)). unfold firstGap. destruct (Nat.eqb w top) eqn:D.
    - apply Nat.eqb_eq in D. specialize (Eb D). lia.
    - lia. }
  destruct (enter_rung b r _ x q s top w e (proj1 R0) X Q (proj1 Z0) (proj2 Z0) H)
    as (a & c & Ea & C & Ma).
  set (j:=q+(if b then 1 else x)) in *.
  assert (J0:q<=j<=q+1) by (unfold j;destruct b;lia).
  assert (J1:j+(top-w)+(1-x)+w=q+p+(if b then 1-x else 1)).
  { unfold j,top,topB in *. destruct b;lia. }
  assert (D:(if b then 1-x else 1)<=1) by (destruct b;lia).
  destruct (tail_wordR r P w (1-x) j c a (3*e+20)%N (top-w) (lastGap p w e)
    (p+1) (g2-bnE (p+1))%N R0 L ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) C
    ltac:(lia) ltac:(eapply Z.le_trans;[apply Cost;lia|exact Wh]) S3
    ltac:(split;[eapply Z.le_trans;[apply Cost;lia|lia]|exact (proj2 S4)]) RR
    ltac:(split;[eapply Z.le_trans;[apply Cost;lia|exact (proj1 Bg)]|exact (proj2 Bg)]) Ma)
    as (t & Et & Mt).
  exists t. split.
  - exact (lin3f79_base.first_join _ _ _ _ _ _ _ (rung_first _ _ _ _ _ _ _ CB CG Ea)
      (vtl_okL _ _ _ _ _ _ _ Et)).
  - rewrite J1 in Mt. replace (1-(1-x)) with x in Mt by lia.
    replace (q+p+(if b then 1-x else 1)+(p+1)+5) with (q+2*p+6+(if b then 1-x else 1)) in Mt by lia.
    exact Mt.
Qed.
End lin3xw8_marg.

Module lin3xx5_room.
(* The short word with too little room, with a margin that is polynomial in P0K.  X = 4^PK, p = 2 PK + 2.
   rungMarg   : 2048 (ceiling + 2)^4, ceiling = (4 P0K + 16)^2: every pair count the reading meets has BQ <= rungMarg (marg_BQ), and rungMarg <= 4^P0K (marg_p4).
   rungOKm    : on the ladder with the margin rungMarg: d = need - rest on a rung w, 2 LpN w + M < d <= 8 LpN w - M, |d - 5 LpN w| >= M + 3.
   rung_readm : the short word and the older word read under rungOKm: the same exit (KV, digit x, residue of the older word's gap).
   The level is a variable. *)
Import lin3m2_ahalf lin3b1_jump lin3e213_pair lin3e222_pair lin3e35_kap lin3e707_train lin3f10_guard lin3e213_train lin3e216_room lin3e707_token lin3e707_cost
 lin3e223_place lin3e20_zone lin3e51_wakef lin3e17_law lin3e93_sweep.
Local Notation BQ := lin3e111_marg.BQ.
Local Notation rN := lin3e105_skel.rN.
Local Notation margin := lin3e714_reserve.margin.
Local Opaque lin3e111_marg.BQ p4.
Definition rungMarg ka : Z := (2048*(Z.of_nat (lin3e707_train.ceiling ka)+2)^4)%Z.
Lemma marg_BQ ka y : y<=lin3e707_train.ceiling ka -> (BQ y<=rungMarg ka)%Z.
Proof.
 intro Y. pose proof (lin3e123_tg.BQ_poly y) as B. unfold rungMarg.
 assert ((Z.of_nat y+2)^4<=(Z.of_nat (lin3e707_train.ceiling ka)+2)^4)%Z by (apply Z.pow_le_mono_l;lia). lia.
Qed.
Lemma marg_100 ka : (100<=rungMarg ka)%Z.
Proof. unfold rungMarg. assert (16<=(Z.of_nat (lin3e707_train.ceiling ka)+2)^4)%Z by (change 16%Z with (2^4)%Z;apply Z.pow_le_mono_l;lia). lia. Qed.
Lemma marg_p4 ka : 3<=ka -> (rungMarg ka<=p4 (P0K ka))%Z.
Proof.
 intro K. pose proof (proj1 (lin3e707_token.large_scale ka K)) as Big.
 pose proof (lin3e707_cost.poly_cost (P0K ka) (P0K ka) (lin3e707_train.ceiling ka) ltac:(lia) ltac:(lia) (le_n _)).
 unfold rungMarg. lia.
Qed.
(* The distance to the edge of a rung leaves room for the cost of the register. *)
Definition rungNm ka (b:bool) (rest:Z) : Prop := exists w,P0K ka+2<=w<=lin3xw2_room.topB b (2*PK ka+2) /\ let d:=(Z.of_N (lin3xw2_room.needB b (2*PK ka+2))-rest)%Z in
 (2*Z.of_N (LpN w)+rungMarg ka<d<=8*Z.of_N (LpN w)-rungMarg ka)%Z /\ (rungMarg ka+3<=Z.abs (d-5*Z.of_N (LpN w)))%Z.
Definition rungOKm ka b (rest:nat) : Prop := rungNm ka b (Z.of_nat rest).
Local Notation short_d := lin3xw2_room.short_d.
Local Notation topB := lin3xw2_room.topB.
Local Notation needB := lin3xw2_room.needB.
Local Notation holdsB := lin3xw2_room.holdsB.
Lemma rung_testm ka b w rest : 3<=ka -> P0K ka+2<=w<=topB b (2*PK ka+2) -> let d:=short_d ka b rest in
 (2*Z.of_N (LpN w)+rungMarg ka<d<=8*Z.of_N (LpN w)-rungMarg ka)%Z -> (rungMarg ka+3<=Z.abs (d-5*Z.of_N (LpN w)))%Z ->
 holdsB b (2*PK ka+2) w (N.of_nat rest) /\ (Z.of_N (N.of_nat rest+8*LpN w-needB b (2*PK ka+2))=8*Z.of_N (LpN w)-d)%Z.
Proof.
 intros K W d Hd H5. destruct (lin3e707_token.large_scale ka K) as (Big & B1 & B2).
 assert (PKe:PK ka=2*P0K ka+2) by reflexivity.
 assert (Wp:w<=2*PK ka+2) by (unfold topB in W;destruct b;lia).
 assert (Bw:(BQ w<=rungMarg ka)%Z) by (apply marg_BQ;unfold lin3e707_train.ceiling;rewrite Nat.pow_2_r;nia).
 pose proof (lin3xs8_ladder.poly_BQ w) as Po. pose proof (LpN_eq w) as Ew.
 unfold d,short_d in *. split; [|lia].
 unfold holdsB,lin3xs8_ladfold.onRung.
 unfold lin3w58_desc.bandR. destruct (Z.abs_spec (Z.of_N (needB b (2*PK ka+2))-Z.of_nat rest-5*Z.of_N (LpN w))) as [A|A]; lia.
Qed.
Theorem rung_readm r ka b x q s rest G0 : let p:=2*PK ka+2 in let Y:=p4 (upperP ka) in
 x<=1 -> rOK r -> 3<=ka -> rungOKm ka b rest -> lin3f15_child.rearPrice ka G0 -> 64<=q -> q+2*p+8<=lin3e707_train.ceiling ka ->
 (if b then margin r Y K1 (1-x) q 0 s else margin r Y KE x q 0 s) ->
 exists obj len a,lin3i03_meter.StepM s obj len a /\ margin r Y KV x (q+2*p+6+(if b then 1-x else 1)) (rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK ka+3))) a /\
  forall Z,obj Z=WOv (2*PK ka+3) *> [S0]^^rest *> lin3e222_pair.olderGap ka G0 Z.
Proof.
 intros p Y X1 R0 K (w & W & Hd & H5) (Bc & Wlo & Whi) Q64 Qc M. cbv zeta in Hd,H5. fold (short_d ka b rest) in Hd,H5.
 destruct (rung_testm ka b w rest K W Hd H5) as (TB & Ee). fold p in TB,Ee,W.
 destruct (lin3e707_token.large_scale ka K) as (Big & B1 & B2).
 assert (PKe:PK ka=2*P0K ka+2) by reflexivity.
 set (P:=upperP ka) in *. set (g1:=N.of_nat rest) in *. set (g2:=N.of_nat G0) in *.
 assert (UPe:P=4*PK ka+8) by (unfold P,upperP,Pnx;lia).
 assert (Ep:2*PK ka+3=p+1) by (unfold p;lia). rewrite Ep in Bc,Wlo,Whi|-*.
 pose proof (lin3w59_bridge.bnE_bneed _ _ Bc) as EB.
 assert (Hg2:(lin3v07_zero.bnE (p+1)<=g2)%N).
 { rewrite EB. unfold lin3e51_wakef.bchk in Bc. apply andb_true_iff in Bc as [_ Bc]. apply N.leb_le in Bc. exact Bc. }
 pose proof (marg_p4 ka K) as MP4.
 assert (C1:(p4 (P0K ka)<=p4 P)%Z) by (apply lin3e216_room.compare_p4;lia).
 assert (L6:(rungMarg ka<=Z.of_N (6*LpN (p-1)))%Z).
 { pose proof (lin3e17_law.LpN_Z (p-1)) as Lz. rewrite <-p4_eq,lin3e213_train.fourS in Lz.
   pose proof (lin3e216_room.compare_p4 (P0K ka) (p-1) ltac:(lia)).
   pose proof (marg_100 ka). lia. }
 assert (Gb:(rungMarg ka<=Z.of_N (g2-lin3v07_zero.bnE (p+1))<=64*p4 P)%Z) by (rewrite EB;lia).
 destruct (lin3xw8_marg.ladder_step b (rungMarg ka) r P p w x q s g1 g2 X1 R0 ltac:(lia)
   ltac:(lia) Q64 TB Hg2 ltac:(intros;apply marg_BQ;lia) L6 ltac:(lia) ltac:(intros;lia) Gb M)
   as (a & Step & A).
 rewrite <-EB. exists (lin3xs8_ladfold.ladO p g1 g2),(lin3xs8_ladfold.ladL p g1 g2),a.
 split;[exact Step|]. split;[exact A|].
 intro Z0. unfold lin3xs8_ladfold.ladO,lin3e222_pair.olderGap,g1,g2. rewrite !Nat2N.id.
 replace (sizeM ka) with (S (p+1)) by (unfold sizeM,PEof,p;lia).
 rewrite lin3e77_real.WOv_fzB by lia. replace (p+1) with (S p) by lia. rewrite lin3e77_real.WOv_fzB by lia. reflexivity.
Qed.
(* the need in units of X^2 = 16^PK, and the cuts 2-adically *)
Lemma need_form ka b : 3<=ka -> let X:=(4^Z.of_nat (PK ka))%Z in let top:=topB b (2*PK ka+2) in
 exists de,(Z.of_N (needB b (2*PK ka+2))=8*Z.of_N (LpN top)+de /\ 3*Z.of_N (LpN top)+1=16*lin3xw2_room.unitB b*(X*X) /\ -(10*Z.of_nat (PK ka)+22)<=de<=1)%Z.
Proof.
 intros K X top. destruct (lin3e707_token.large_scale ka K) as (Big & B1 & B2).
 assert (Nd:(8*Z.of_N (LpN top)-5*Z.of_nat (2*PK ka+2)-12<=Z.of_N (needB b (2*PK ka+2))<=8*Z.of_N (LpN top)+1)%Z).
 { destruct (lin3w58_band.fzcl_m4 (2*PK ka+2) ltac:(lia)) as (z & Ez & Bz).
   pose proof (lin3xw2_room.need_cells b (2*PK ka+2) ltac:(lia)). unfold top. rewrite LpN_eq. lia. }
 exists (Z.of_N (needB b (2*PK ka+2))-8*Z.of_N (LpN top))%Z. split;[lia|]. split;[|lia].
 pose proof (lin3e17_law.LpN_Z top) as Lz. unfold top,topB,lin3xw2_room.unitB,X in *. destruct b.
 - replace (Z.of_nat (S (2*PK ka+2-1))) with (2+Z.of_nat (PK ka)+Z.of_nat (PK ka))%Z in Lz by lia. rewrite !Z.pow_add_r in Lz by lia. change (4^2)%Z with 16%Z in Lz. lia.
 - replace (Z.of_nat (S (2*PK ka+2))) with (3+Z.of_nat (PK ka)+Z.of_nat (PK ka))%Z in Lz by lia. rewrite !Z.pow_add_r in Lz by (clear;lia).
   change (4^3)%Z with 64%Z in Lz. lia.
Qed.
Lemma cut_form w s : (0<=s)%Z -> (s+3<=2*Z.of_nat w+2)%Z -> exists be,(3*Z.of_N (LpN w)=8*2^s*be-1)%Z.
Proof.
 intros S0 Sw. pose proof (lin3e17_law.LpN_Z w) as Lz. exists (2^(2*Z.of_nat w+2-s-3))%Z.
 replace (4^Z.of_nat (S w))%Z with (2^(2*Z.of_nat w+2))%Z in Lz.
 - replace (8*2^s*2^(2*Z.of_nat w+2-s-3))%Z with (2^(3+s+(2*Z.of_nat w+2-s-3)))%Z by (rewrite !Z.pow_add_r by lia;reflexivity).
   replace (3+s+(2*Z.of_nat w+2-s-3))%Z with (2*Z.of_nat w+2)%Z by ring. lia.
 - change 4%Z with (2^2)%Z. rewrite <-Z.pow_mul_r by lia. f_equal. lia.
Qed.
End lin3xx5_room.
