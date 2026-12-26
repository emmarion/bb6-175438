(* lin3xs6_z_w35_link: lin3w35_link WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w35_link. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e223_place lin3e331_unit lin3e41_tow lin3e716_iter lin3e729_slots lin3e766_roll lin3e93_sweep lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_meter lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i44_tape lin3xs6_z_i44_tape lin3i48_level lin3r_rules lin3v11_tielevel lin3xs6_z_v11_tielevel lin3v11_tierows lin3xs6_z_v11_tierows lin3v13_link lin3xs6_z_v13_link lin3v13_scan lin3xs6_z_v13_scan.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e331_unit lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e766_roll lin3e729_slots lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3h97_link lin3xs6_z_h97_link lin3e93_sweep.
From L3 Require Import lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i03_meter lin3i44_tape lin3xs6_z_i44_tape.
From L3 Require Import lin3v11_tierows lin3xs6_z_v11_tierows lin3v13_scan lin3xs6_z_v13_scan lin3v13_link lin3xs6_z_v13_link.
From L3 Require Import lin3w35_link.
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
Theorem row_linkV_lo mg d r u m v f lo hi q s :
 let P:=dP d in
 rowGuardV mg d r u (u/2) m v f lo hi -> u<m -> lo<=q<=hi -> stateG mg P f q s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+1) (Pnx P) (botG (FE,3) v) q' e /\
  q<=q'+2 /\ q'<=q+rowGrow d r u m /\ q+(m-u)*(P+3)<=q'+2 /\
  forall T,den (rowRuns d r u m v T) 0inf=obj (den T 0inf).
Proof.
 intros P G Um Q H. unfold rowGuardV,rowGrow,rowRuns,afterPasses,midG in *. cbv zeta in G. fold P in G|-*.
 remember (m-u) as t eqn:Et.
 remember (savedCount d r u (u/2) t) as c eqn:Ec.
 destruct G as (R0 & R0' & L & Ok & Gd & [Len Tg] & Gk & Nv & Bg & Lo & Hi).
 assert (Lo64:64<=q) by (unfold Pnx in Lo;lia).
 pose proof (savedV_le d r u (u/2) t Gd) as Sv. rewrite <-Ec in Sv.
 destruct (gaps_G mg P f _ q s R0 L Tg Lo64 ltac:(rewrite Len;lia) ltac:(rewrite Len;exact Gk) H) as (e1 & E1 & M1).
 rewrite Len in M1.
 assert (Adj:gapAdjG f c<=1 /\ gapAdjG f c<=c) by (unfold gapAdjG;destruct c,(fst f);lia).
 pose proof (trainM_ok _ _ _ E1) as Run1.
 destruct t as [|a];[exfalso;lia|].
 destruct (row_restV_lo mg d r u (u/2) (S a) v (gapsG f c) (q+c-gapAdjG f c) e1 R0 R0' L Ok Gd Nv Bg
   ltac:(fold P;lia) ltac:(fold P;lia) M1) as (o2 & l2 & e & q' & Run & M & W1 & W2 & W3 & D). fold P in M,W1,W2,W3,D. rewrite <-Ec in W3.
 do 3 eexists. exists q'.
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run)|].
 split;[exact M|]. split;[lia|]. split;[lia|]. split;[lia|].
 intro T. rewrite trailRuns_den,markers,D. reflexivity.
Qed.
Definition okT (mg:Z) (P:nat) (f:gfront) (lo HI:nat) (ws:list rowD) (fs:list gfront) : Prop :=
 match ws,fs with
 | (d,r,u,m,v)::ws',f'::fs' => dP d=P /\ u<m /\ rowGuardV mg d r u (u/2) m v f lo HI /\ botG (FE,3) v=f' /\
     lin3xs6_z_v11_tielevel.okL2 (mg+1)%Z (Pnx P) f' lo HI ws' fs'
 | _,_ => False
 end.
Lemma guard_weakV mg d r u h m v f lo hi lo' hi' :
 rowGuardV mg d r u h m v f lo hi -> lo<=lo' -> hi'<=hi -> rowGuardV mg d r u h m v f lo' hi'.
Proof.
 unfold rowGuardV. cbv zeta. intros (A & B & C & D & E & F & G & H & I & J & K) L1 L2.
 repeat (split;[assumption|]). split;lia.
Qed.
Definition rowsOKT mg P (f:gfront) lo hi (ws:list rowD) : Prop :=
 match ws with
 | (d,r,u,m,v)::ws'=>dP d=P /\ u<m /\ rowGuardV mg d r u (u/2) m v f (lo+2*length ws') hi /\
    rowsOKG2 (mg+1)%Z (Pnx P) (botG (FE,3) v) lo (hi+rowGrow d r u m) ws'
 | _=>False end.
Lemma okT_ok ws fs mg P f lo hi HI :
 okT mg P f lo HI ws fs -> hi+rowsGrow ws<=HI -> rowsOKT mg P f lo hi ws /\ rowsFrontT f ws=List.last fs f.
Proof.
 destruct ws as [|[[[[d r] u] m] v] ws];[intros []|]. destruct fs as [|f' fs];[intros []|].
 cbn [okT rowsGrow rowsOKT rowsFrontT]. intros (EP & Um & G & EF & Rest) Hi.
 destruct (lin3xs6_z_v11_tielevel.okL2_ok ws fs (mg+1)%Z (Pnx P) f' lo (hi+rowGrow d r u m) HI Rest ltac:(lia)) as (A & B).
 rewrite EF. split;[|rewrite lin3i48_level.last_cons;exact B].
 split;[exact EP|]. split;[exact Um|]. split;[|exact A]. apply (guard_weakV mg d r u (u/2) m v f lo HI);[exact G|lia|lia].
Qed.
Theorem rows_linkT ws mg P f lo hi q s :
 rowsOKT mg P f lo hi ws -> lo+2*length ws<=q<=hi -> stateG mg P f q s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+Z.of_nat (length ws)) (liftP (length ws) P) (rowsFrontT f ws) q' e /\
  q<=q'+2*length ws /\ q'<=q+rowsGrow ws /\ q+rowsLowG ws<=q'+2*length ws /\
  forall T,den (rowsRuns ws T) 0inf=obj (den T 0inf).
Proof.
 destruct ws as [|[[[[d r] u] m] v] ws];[intros []|].
 cbn [rowsOKT rowsFrontT]. intros (EP & Um & G & Rest) Q H. subst P. cbn [length] in Q.
 destruct (row_linkV_lo mg d r u m v f _ hi q s G Um ltac:(lia) H) as (o1 & l1 & e1 & q1 & Run1 & M1 & W1 & W1' & V1 & D1).
 destruct (rows_linkG2_lo ws _ _ _ _ _ q1 e1 Rest ltac:(lia) M1) as (o2 & l2 & e2 & q2 & Run2 & M2 & W2 & W2' & V2 & D2).
 exists (fun x:side=>o1 (o2 x)),(l1+l2),e2,q2. cbn [length liftP rowsGrow rowsRuns rowsLowG].
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[replace (mg+Z.of_nat (S (length ws)))%Z with (mg+1+Z.of_nat (length ws))%Z by lia;exact M2|].
 split;[lia|]. split;[lia|]. split;[lia|].
 intro T. rewrite D1,D2. reflexivity.
Qed.
Theorem met_front_rowsT M m fr q d r u h mm v ws lo hi (X:list run) (src:Q*tape) :
 let P:=upperP (S m+2) in let sc:=savedCount d r u h (mm-u) in
 dP d=P -> u<mm -> h<=u/2+1 -> fr<>FV ->
 rowGuardV 9 d r u h mm v (fr,3) (lo+2*length ws+1) hi ->
 rowsOKT 10 (Pnx P) (botG (FE,3) v) lo (hi+rowGrow d r u mm) ws ->
 lo+2*length ws+1<=q<=hi ->
 metAt M m (frontS 9 P fr (q+sc)) (den (rearAfter d r u h (mm-u) (slotRuns (dP d) v (rowsRuns ws X)))) src ->
 exists dst q',src -[tm]->* dst /\ q<=q'+2*length ws+1 /\ q'<=q+rowsGrow ((d,r,u,mm,v)::ws) /\
  q+rowsLowG ((d,r,u,mm,v)::ws)<=q'+2*length ws+1 /\
  atGM M m (10+Z.of_nat (length ws)) (liftP (length ws) (Pnx P)) (rowsFrontT (botG (FE,3) v) ws) q' X dst.
Proof.
 intros P sc Ed Um Hh Nf G Rest Q Fm.
 set (Qe:=fun e:sst=>exists q2,q<=q2+2*length ws+1 /\ q2<=q+rowsGrow ((d,r,u,mm,v)::ws) /\
   q+rowsLowG ((d,r,u,mm,v)::ws)<=q2+2*length ws+1 /\
   stateG (10+Z.of_nat (length ws)) (liftP (length ws) (Pnx P)) (rowsFrontT (botG (FE,3) v) ws) q2 e).
 match type of Fm with metAt _ _ _ (den ?B) _ =>
  assert (St:forall s,frontS 9 P fr (q+sc) s -> exists ob len e,StepM s ob len e /\ Qe e /\
    den B 0inf=ob (den X 0inf)) end.
 { intros s F.
   assert (F':frontS 9 (dP d) fr (q+sc) s) by (rewrite Ed;exact F).
   destruct (row_afterV_lo 9 d r u h mm v fr _ hi q s G Um Hh Q Nf F') as (o1 & l1 & e1 & q1 & Run1 & M1 & W1 & W1' & V1 & D1).
   rewrite Ed in M1.
   destruct (rows_linkT ws 10%Z (Pnx P) _ lo (hi+rowGrow d r u mm) q1 e1 Rest ltac:(lia) M1)
     as (o2 & l2 & e2 & q2 & Run2 & M2 & W2 & W2' & V2 & D2).
   pose proof (StepM_trans _ _ _ _ _ _ _ Run1 Run2) as Run.
   do 2 eexists. exists e2. split;[exact Run|]. split.
   - exists q2. split;[lia|]. split;[cbn [rowsGrow];lia|]. split;[cbn [rowsLowG];lia|]. exact M2.
   - cbv beta. rewrite D1,D2. reflexivity. }
 destruct (met_step M m _ Qe _ (den X) src St Fm) as (dst & Run & (e & W & G0 & t & (q2 & B1 & B2 & B3 & Fe) & Rp & Ec & Mt)).
 exists dst,q2. split;[exact Run|]. split;[exact B1|]. split;[exact B2|]. split;[exact B3|].
 exists e,W,G0,t. exact (conj Fe (conj Rp (conj Ec Mt))).
Qed.
