(* lin3xs6_z_v13_link: lin3v13_link WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v13_link. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e223_place lin3e257_budget lin3e41_tow lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e725_tag lin3e727_six lin3xs6_z_e727_six lin3e729_slots lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3h97_row lin3i03_meter lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i44_link lin3xs6_z_i44_link lin3i44_tape lin3xs6_z_i44_tape lin3r_rules lin3v11_tierows lin3xs6_z_v11_tierows lin3v13_scan lin3xs6_z_v13_scan lin3v13_slot lin3xs6_z_v13_slot.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e725_tag lin3e727_six lin3xs6_z_e727_six lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e257_budget lin3e729_slots lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3h97_link lin3xs6_z_h97_link lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i03_meter lin3i44_link lin3xs6_z_i44_link lin3i44_tape lin3xs6_z_i44_tape.
From L3 Require Import lin3v11_tierows lin3xs6_z_v11_tierows lin3v13_slot lin3xs6_z_v13_slot lin3v13_scan lin3xs6_z_v13_scan.
From L3 Require Import lin3v13_link.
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
Definition rowGuardV mg d r u h m (v:lin3e257_budget.fields) (f:gfront) lo hi :=
 let P:=dP d in let t:=m-u in let c:=savedCount d r u h t in
 rOK mg /\ rOK (mg+1) /\ 128<=P /\ (0<t -> lin3h97_row.rowOK d r u) /\
 guardsV d r u h t /\ pricesFit d r m c /\
 gapsOKG f c /\ (0<t -> snd (gapsG f c)=3 /\ fst (gapsG f c)<>FV) /\
 botOKG P (midG f c t) v /\
 Z.to_nat (mg-536870912)+(Pnx P+39)<=lo /\ hi+rowGrow d r u m+3<=limit P.
Lemma row_restV_lo mg d r u h t v f qa s :
 let P:=dP d in
 rOK mg -> rOK (mg+1) -> 128<=P -> (0<t -> lin3h97_row.rowOK d r u) -> guardsV d r u h t ->
 (0<t -> snd f=3 /\ fst f<>FV) ->
 botOKG P (match t with 0=>f | S _=>(FE,3) end) v ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=qa -> qa+t*(P+3)+h+3*P+12<=limit P ->
 stateG mg P f qa s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+1) (Pnx P) (botG (match t with 0=>f | S _=>(FE,3) end) v) q' e /\
  qa<=q'+1 /\ q'<=qa+t*(P+3)+h+3*P+9 /\ qa+t*(P+3)<=q'+1+savedCount d r u h t /\
  forall T,den (rearAfter d r u h t (slotRuns P v T)) 0inf=obj (den T 0inf).
Proof.
 intros P R0 R0' L Ok Gd Nv Bg Lo Hi H.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 pose proof (savedV_le d r u h t Gd) as Sv.
 destruct t as [|a].
 - cbn [rearAfter].
   destruct (bottom_linkG mg P f v qa s R0 R0' L Bg Lo ltac:(lia) H) as (o & l & e & q' & Run & M & W1 & W2 & D).
   exists o,l,e,q'. split;[exact Run|]. split;[exact M|]. split;[lia|]. split;[lia|]. split;[lia|exact D].
 - specialize (Nv ltac:(lia)). specialize (Ok ltac:(lia)). destruct f as [fr b]. cbn [fst snd] in Nv. destruct Nv as [-> Nf].
   set (fb:=match fr with F1=>true | _=>false end).
   assert (M1':funding mg fb P qa 3 s).
   { unfold fb,stateG in *. cbn [fst snd] in H. destruct fr;[exact H|exact H|congruence]. }
   destruct (rewind_v d r u Ok mg u h (S a) R1 (le_n u) Gd fb qa s ltac:(unfold Pnx in Lo;lia)
     ltac:(fold P;lia) M1') as (o2 & l2 & e2 & y & Run2 & M2 & Sz & D2).
   fold P in Sz.
   assert (Bot:exists o l e q',StepM e2 o l e /\ stateG (mg+1) (Pnx P) (botG (FE,3) v) q' e /\
     y<=q'+1 /\ q'<=y+3*P+9 /\ forall T,den (slotRuns P v T) 0inf=o (den T 0inf)).
   { destruct ((match a with 0=>negb fb | S _=>true end) && tightAt d r u h)%bool;cbn [endF] in M2.
     - exact (bottom_linkV mg P v y e2 R0 R0' L Bg ltac:(lia) ltac:(lia) M2).
     - exact (lin3xs6_z_i44_link.bottom_linkG mg P (FE,3) v y e2 R0 R0' L Bg ltac:(lia) ltac:(lia) M2). }
   destruct Bot as (o & l & e & q' & Run & M & W1 & W2 & D).
   do 3 eexists. exists q'.
   split;[exact (StepM_trans _ _ _ _ _ _ _ Run2 Run)|].
   split;[exact M|]. split;[lia|]. split;[lia|]. split;[lia|].
   intro T. rewrite D2,D. reflexivity.
Qed.
Theorem row_afterV_lo mg d r u h m v fr lo hi q s :
 let P:=dP d in let t:=m-u in let c:=savedCount d r u h t in
 rowGuardV mg d r u h m v (fr,3) lo hi -> u<m -> h<=u/2+1 -> lo<=q<=hi -> fr<>FV ->
 frontS mg P fr (q+c) s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+1) (Pnx P) (botG (FE,3) v) q' e /\
  q<=q'+1 /\ q'<=q+rowGrow d r u m /\ q+(m-u)*(P+3)<=q'+1 /\
  forall T,den (rearAfter d r u h t (slotRuns (dP d) v T)) 0inf=obj (den T 0inf).
Proof.
 intros P t0 c0 G Um Hh Q Nf H. unfold rowGuardV,rowGrow,midG in *. cbv zeta in G. fold P in G|-*.
 subst c0. subst t0.
 destruct (m-u) as [|a] eqn:Et;[lia|].
 assert (Es:savedCount d r u (u/2) (S a)=savedCount d r u h (S a)) by reflexivity.
 rewrite Es in G.
 remember (savedCount d r u h (S a)) as c eqn:Ec.
 destruct G as (R0 & R0' & L & Ok & Gd & [Len Tg] & Gk & Nv & Bg & Lo & Hi).
 assert (Ag:gapsG (fr,3) c=(fr,3)) by (destruct c;[reflexivity|];destruct fr;[reflexivity|reflexivity|congruence]).
 rewrite Ag in *.
 destruct (row_restV_lo mg d r u h (S a) v (fr,3) (q+c) s R0 R0' L Ok Gd ltac:(intros _;split;[reflexivity|exact Nf]) Bg
   ltac:(fold P;lia) ltac:(fold P;lia) H)
   as (o2 & l2 & e & q' & Run & M & W1 & W2 & W3 & D). fold P in M,W1,W2,W3,D. rewrite <-Ec in W3.
 exists o2,l2,e,q'. split;[exact Run|]. split;[exact M|]. split;[lia|]. split;[lia|]. split;[lia|exact D].
Qed.
Theorem met_front_rowsV2 M m fr q d r u h mm v ws lo hi (X:list run) (src:Q*tape) :
 let P:=upperP (S m+2) in let sc:=savedCount d r u h (mm-u) in
 dP d=P -> u<mm -> h<=u/2+1 -> fr<>FV ->
 rowGuardV 9 d r u h mm v (fr,3) (lo+2*length ws+1) hi ->
 rowsOKG2 10 (Pnx P) (botG (FE,3) v) lo (hi+rowGrow d r u mm) ws ->
 lo+2*length ws+1<=q<=hi ->
 metAt M m (frontS 9 P fr (q+sc)) (den (rearAfter d r u h (mm-u) (slotRuns (dP d) v (rowsRuns ws X)))) src ->
 exists dst q',src -[tm]->* dst /\ q<=q'+2*length ws+1 /\ q'<=q+rowsGrow ((d,r,u,mm,v)::ws) /\
  q+rowsLowG ((d,r,u,mm,v)::ws)<=q'+2*length ws+1 /\
  atGM M m (10+Z.of_nat (length ws)) (liftP (length ws) (Pnx P)) (rowsFrontG2 (botG (FE,3) v) ws) q' X dst.
Proof.
 intros P sc Ed Um Hh Nf G Rest Q Fm.
 set (Qe:=fun e:sst=>exists q2,q<=q2+2*length ws+1 /\ q2<=q+rowsGrow ((d,r,u,mm,v)::ws) /\
   q+rowsLowG ((d,r,u,mm,v)::ws)<=q2+2*length ws+1 /\
   stateG (10+Z.of_nat (length ws)) (liftP (length ws) (Pnx P)) (rowsFrontG2 (botG (FE,3) v) ws) q2 e).
 match type of Fm with metAt _ _ _ (den ?B) _ =>
  assert (St:forall s,frontS 9 P fr (q+sc) s -> exists ob len e,StepM s ob len e /\ Qe e /\
    den B 0inf=ob (den X 0inf)) end.
 { intros s F.
   assert (F':frontS 9 (dP d) fr (q+sc) s) by (rewrite Ed;exact F).
   destruct (row_afterV_lo 9 d r u h mm v fr _ hi q s G Um Hh Q Nf F') as (o1 & l1 & e1 & q1 & Run1 & M1 & W1 & W1' & V1 & D1).
   rewrite Ed in M1.
   destruct (rows_linkG2_lo ws 10%Z (Pnx P) _ lo (hi+rowGrow d r u mm) q1 e1 Rest ltac:(lia) M1)
     as (o2 & l2 & e2 & q2 & Run2 & M2 & W2 & W2' & V2 & D2).
   pose proof (StepM_trans _ _ _ _ _ _ _ Run1 Run2) as Run.
   do 2 eexists. exists e2. split;[exact Run|]. split.
   - exists q2. split;[lia|]. split;[cbn [rowsGrow];lia|]. split;[cbn [rowsLowG];lia|]. exact M2.
   - cbv beta. rewrite D1,D2. reflexivity. }
 destruct (met_step M m _ Qe _ (den X) src St Fm) as (dst & Run & (e & W & G0 & t & (q2 & B1 & B2 & B3 & Fe) & Rp & Ec & Mt)).
 exists dst,q2. split;[exact Run|]. split;[exact B1|]. split;[exact B2|]. split;[exact B3|].
 exists e,W,G0,t. exact (conj Fe (conj Rp (conj Ec Mt))).
Qed.
