(* lin3xs6_z_x47_link: lin3x47_link WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x47_link. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e17_val lin3e20_zone lin3e223_place lin3e41_tow lin3e51_sweepv lin3e525_tick lin3e707_cost lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e717_paid lin3e718_object lin3e727_six lin3xs6_z_e727_six lin3e729_slots lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_meter lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i44_tape lin3xs6_z_i44_tape lin3r_rules lin3v11_tierows lin3xs6_z_v11_tierows lin3v13_link lin3xs6_z_v13_link lin3v13_scan lin3xs6_z_v13_scan lin3v13_slot lin3xs6_z_v13_slot.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e17_val lin3e20_zone lin3e41_tow lin3e51_sweepv lin3e223_place lin3e525_tick lin3e707_cost lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e717_paid lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e718_object lin3e716_iter lin3e727_six lin3xs6_z_e727_six lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e729_slots lin3f10_guard lin3xs6_z_f10_guard lin3e707_cost lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3e714_step lin3xs6_z_e714_step lin3h97_link lin3xs6_z_h97_link lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3e718_object lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i03_meter lin3i44_tape lin3xs6_z_i44_tape.
From L3 Require Import lin3v11_tierows lin3xs6_z_v11_tierows lin3v13_slot lin3xs6_z_v13_slot lin3v13_scan lin3xs6_z_v13_scan lin3v13_link lin3xs6_z_v13_link lin3e727_six lin3xs6_z_e727_six lin3e718_object.
From L3 Require Import lin3x47_link.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Transparent rearAfter savedCount.
Local Notation endBounds := lin3e717_paid.endBounds.
Lemma bottom_paid mg P v g y s (tight:bool) :
 rOK mg -> rOK (mg+1) -> 128<=P -> botOKG P (FE,3) v -> endBounds P (y+P+1) g ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+15<=limit P ->
 endF mg P tight y s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+1) (Pnx P) (botG (FE,3) v) q' e /\ y+P+2<=q' /\ q'<=y+4*P+12 /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some g) (slotRuns P v T))) 0inf=obj (den T 0inf).
Proof.
 intros R0 R1 L Bg ([A B] & Rs) Q Lim H.
 assert (R:(1<=mg)%Z) by (unfold rOK in R0;lia).
 assert (Q64:64<=y) by (unfold Pnx in Q;lia).
 assert (Tr:exists a,vtrain s (sixGap P::dtsN P)=Some a /\ funding mg false P (y+P+1) 2 a).
 { destruct tight;cbn [endF] in H.
   - exact (train_V mg P y s R L Q64 ltac:(lia) H).
   - exact (whole_train mg false P y s R L Q64 ltac:(lia) H). }
 destruct Tr as (a & E & F).
 assert (S0:=small_cost P (y+P+1) L ltac:(unfold limit in Lim;lia)).
 destruct (bank_end mg (p4 P) KE 1 (y+P+1) a g KV 1 (3+(y+P+1)) R S0 (big_price _ L) ltac:(lia)
   ltac:(discriminate) F A B eq_refl) as (u & V & M).
 rewrite Rs in M.
 assert (O:vobj s (OA (sixGap P::dtsN P) g)=Some u) by (cbn [vobj];rewrite E;exact V).
 assert (M':stateG mg P (FV,3) (S (y+P+3)) u).
 { unfold stateG. cbn [fst snd fK sH]. replace (S (y+P+3)) with (3+(y+P+1)) by lia. exact M. }
 destruct (bottom_linkV mg P v (y+P+3) u R0 R1 L Bg ltac:(lia) ltac:(lia) M') as (o2 & l2 & e & q' & Run & M2 & W1 & W2 & D).
 do 3 eexists. exists q'. split;[exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) Run)|].
 split;[exact M2|]. split;[lia|]. split;[lia|].
 intro T. rewrite (view_unit [sixGap P] P g _ ltac:(lia)). rewrite D. reflexivity.
Qed.
Theorem row_afterP mg d r u h m v g fr lo hi q s :
 let P:=dP d in let t:=m-u in let c:=savedCount d r u h t in
 rowGuardV mg d r u h m v (fr,3) lo (hi+P+3) -> (forall y,y<=limit P -> endBounds P y g) ->
 u<m -> h<=u/2+1 -> lo<=q<=hi -> fr<>FV ->
 frontS mg P fr (q+c) s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+1) (Pnx P) (botG (FE,3) v) q' e /\
  q<=q'+1 /\ q'<=q+growP d r u h m /\ q+(m-u)*(P+3)<=q'+1 /\
  forall T,den (rearAfter d r u h t (trailRuns [sixGap P] (runsA P (Some g) (slotRuns P v T)))) 0inf=obj (den T 0inf).
Proof.
 intros P t0 c0 G EB Um Hh Q Nf H. unfold rowGuardV,rowGrow,growP,midG in *. cbv zeta in G. fold P in G|-*.
 subst c0. subst t0.
 destruct (m-u) as [|a] eqn:Et;[lia|].
 assert (Es:savedCount d r u (u/2) (S a)=savedCount d r u h (S a)) by reflexivity.
 rewrite Es in G|-*.
 remember (savedCount d r u h (S a)) as c eqn:Ec.
 destruct G as (R0 & R0' & L & Ok & Gd & [Len Tg] & Gk & Nv & Bg & Lo & Hi).
 assert (Ag:gapsG (fr,3) c=(fr,3)) by (destruct c;[reflexivity|];destruct fr;[reflexivity|reflexivity|congruence]).
 rewrite Ag in *.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 specialize (Ok ltac:(lia)).
 set (fb:=match fr with F1=>true | _=>false end).
 assert (M1':funding mg fb P (q+c) 3 s).
 { unfold fb,frontS,funding in *. destruct fr;[exact H|exact H|congruence]. }
 destruct (rewind_v d r u Ok mg u h (S a) R1 (le_n u) Gd fb (q+c) s ltac:(unfold Pnx in Lo;lia)
   ltac:(fold P;lia) M1') as (o2 & l2 & e2 & y & Run2 & M2 & Sz & D2).
 fold P in Sz. rewrite <-Ec in Sz.
 destruct (bottom_paid mg P v g y e2 _ R0 R0' L Bg (EB (y+P+1) ltac:(lia)) ltac:(lia) ltac:(lia) M2)
   as (o & l & e & q' & Run & M & W1 & W2 & D).
 do 3 eexists. exists q'.
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run2 Run)|].
 split;[exact M|]. split;[lia|]. split;[lia|]. split;[lia|].
 intro T. rewrite D2,D. reflexivity.
Qed.
Theorem met_front_rowsP M m fr q d r u h mm v g ws lo hi (X:list run) (src:Q*tape) :
 let P:=upperP (S m+2) in let sc:=savedCount d r u h (mm-u) in
 dP d=P -> u<mm -> h<=u/2+1 -> fr<>FV ->
 rowGuardV 9 d r u h mm v (fr,3) (lo+2*length ws+1) (hi+P+3) -> (forall y,y<=limit P -> endBounds P y g) ->
 rowsOKG2 10 (Pnx P) (botG (FE,3) v) lo (hi+growP d r u h mm) ws ->
 lo+2*length ws+1<=q<=hi ->
 metAt M m (frontS 9 P fr (q+sc)) (den (rearAfter d r u h (mm-u) (trailRuns [sixGap P] (runsA P (Some g) (slotRuns P v (rowsRuns ws X)))))) src ->
 exists dst q',src -[tm]->* dst /\ q<=q'+2*length ws+1 /\ q'<=q+growP d r u h mm+rowsGrow ws /\
  q+rowsLowG ((d,r,u,mm,v)::ws)<=q'+2*length ws+1 /\
  atGM M m (10+Z.of_nat (length ws)) (liftP (length ws) (Pnx P)) (rowsFrontG2 (botG (FE,3) v) ws) q' X dst.
Proof.
 intros P sc Ed Um Hh Nf G EB Rest Q Fm.
 set (Qe:=fun e:sst=>exists q2,q<=q2+2*length ws+1 /\ q2<=q+growP d r u h mm+rowsGrow ws /\
   q+rowsLowG ((d,r,u,mm,v)::ws)<=q2+2*length ws+1 /\
   stateG (10+Z.of_nat (length ws)) (liftP (length ws) (Pnx P)) (rowsFrontG2 (botG (FE,3) v) ws) q2 e).
 match type of Fm with metAt _ _ _ (den ?B) _ =>
  assert (St:forall s,frontS 9 P fr (q+sc) s -> exists ob len e,StepM s ob len e /\ Qe e /\
    den B 0inf=ob (den X 0inf)) end.
 { intros s F.
   assert (F':frontS 9 (dP d) fr (q+sc) s) by (rewrite Ed;exact F).
   rewrite <-Ed in G,EB.
   destruct (row_afterP 9 d r u h mm v g fr _ hi q s G EB Um Hh ltac:(lia) Nf F') as (o1 & l1 & e1 & q1 & Run1 & M1 & W1 & W1' & V1 & D1).
   rewrite Ed in M1,V1,D1.
   destruct (rows_linkG2_lo ws 10%Z (Pnx P) _ lo (hi+growP d r u h mm) q1 e1 Rest ltac:(lia) M1)
     as (o2 & l2 & e2 & q2 & Run2 & M2 & W2 & W2' & V2 & D2).
   pose proof (StepM_trans _ _ _ _ _ _ _ Run1 Run2) as Run.
   do 2 eexists. exists e2. split;[exact Run|]. split.
   - exists q2. split;[lia|]. split;[lia|]. split;[cbn [rowsLowG];lia|]. exact M2.
   - cbv beta. rewrite D1,D2. reflexivity. }
 destruct (met_step M m _ Qe _ (den X) src St Fm) as (dst & Run & (e & W & G0 & t & (q2 & B1 & B2 & B3 & Fe) & Rp & Ec & Mt)).
 exists dst,q2. split;[exact Run|]. split;[exact B1|]. split;[exact B2|]. split;[exact B3|].
 exists e,W,G0,t. exact (conj Fe (conj Rp (conj Ec Mt))).
Qed.
