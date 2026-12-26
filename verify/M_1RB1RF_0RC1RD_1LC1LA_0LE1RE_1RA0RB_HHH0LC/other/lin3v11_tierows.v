From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e257_budget lin3e331_unit lin3e41_tow lin3e714_train lin3e716_iter lin3e725_tag lin3e727_six lin3e729_slots lin3e766_roll lin3e93_sweep lin3f10_guard lin3f27_fold lin3f27_link lin3h97_row lin3h97_scan lin3i03_meter lin3i03_scan lin3i42_link lin3i42_low lin3v11_tie.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e331_unit lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e716_iter lin3e725_tag lin3e727_six lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3v11_tie.
Definition rowGuardG2 mg d r u m (v:lin3e257_budget.fields) (f:gfront) lo hi :=
 let P:=dP d in let t:=m-u in let h:=u/2 in let c:=savedCount d r u h t in
 rOK mg /\ rOK (mg+1) /\ 128<=P /\ (0<t -> lin3h97_row.rowOK d r u) /\
 guardsW d r u h t /\ pricesFit d r m c /\
 gapsOKG f c /\ (0<t -> snd (gapsG f c)=3 /\ fst (gapsG f c)<>FV) /\
 botOKG2 P (midG f c t) v /\
 Pnx P+39<=lo /\ hi+rowGrow d r u m+3<=limit P.
Definition rowFrontG2 d r u m v (f:gfront) := botG2 (midG f (savedCount d r u (u/2) (m-u)) (m-u)) v.
Fixpoint rowsOKG2 mg P (f:gfront) lo hi (ws:list rowD) : Prop :=
 match ws with
 | []=>True
 | (d,r,u,m,v)::ws'=>dP d=P /\ rowGuardG2 mg d r u m v f (lo+2*length ws') hi /\
    rowsOKG2 (mg+1)%Z (Pnx P) (rowFrontG2 d r u m v f) lo (hi+rowGrow d r u m) ws'
 end.
Fixpoint rowsFrontG2 (f:gfront) (ws:list rowD) :=
 match ws with []=>f | (d,r,u,m,v)::ws'=>rowsFrontG2 (rowFrontG2 d r u m v f) ws' end.
Lemma row_restG2_lo mg d r u t v f qa s :
 let P:=dP d in
 rOK mg -> rOK (mg+1) -> 128<=P -> (0<t -> lin3h97_row.rowOK d r u) -> guardsW d r u (u/2) t ->
 (0<t -> snd f=3 /\ fst f<>FV) ->
 botOKG2 P (match t with 0=>f | S _=>(FE,3) end) v ->
 Pnx P+36<=qa -> qa+t*(P+3)+u/2+3*P+12<=limit P ->
 stateG mg P f qa s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+1) (Pnx P) (botG2 (match t with 0=>f | S _=>(FE,3) end) v) q' e /\
  qa<=q'+1 /\ q'<=qa+t*(P+3)+u/2+3*P+9 /\ qa+t*(P+3)<=q'+1+savedCount d r u (u/2) t /\
  forall T,den (rearAfter d r u (u/2) t (slotRuns P v T)) 0inf=obj (den T 0inf).
Proof.
 intros P R0 R0' L Ok Gd Nv Bg Lo Hi H.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 pose proof (savedW_le d r u (u/2) t Gd) as Sv.
 destruct t as [|a].
 - cbn [rearAfter].
   destruct (bottom_linkG2 mg P f v qa s R0 R0' L Bg Lo ltac:(lia) H) as (o & l & e & q' & Run & M & W1 & W2 & D).
   exists o,l,e,q'. split;[exact Run|]. split;[exact M|]. split;[lia|]. split;[lia|]. split;[lia|exact D].
 - specialize (Nv ltac:(lia)). specialize (Ok ltac:(lia)). destruct f as [fr b]. cbn [fst snd] in Nv. destruct Nv as [-> Nf].
   set (fb:=match fr with F1=>true | _=>false end).
   assert (M1':funding mg fb P qa 3 s).
   { unfold fb,stateG in *. cbn [fst snd] in H. destruct fr;[exact H|exact H|congruence]. }
   destruct (rewind_c d r u Ok mg u (u/2) (S a) R1 (le_n u) Gd fb qa s ltac:(unfold Pnx in Lo;lia)
     ltac:(fold P;lia) M1') as (o2 & l2 & e2 & y & Run2 & M2 & Sz & D2).
   fold P in Sz.
   destruct (bottom_linkG2 mg P (FE,3) v y e2 R0 R0' L Bg ltac:(lia) ltac:(lia) M2)
     as (o & l & e & q' & Run & M & W1 & W2 & D).
   do 3 eexists. exists q'.
   split;[exact (StepM_trans _ _ _ _ _ _ _ Run2 Run)|].
   split;[exact M|]. split;[lia|]. split;[lia|]. split;[lia|].
   intro T. rewrite D2,D. reflexivity.
Qed.
Theorem row_linkG2_lo mg d r u m v f lo hi q s :
 let P:=dP d in
 rowGuardG2 mg d r u m v f lo hi -> lo<=q<=hi -> stateG mg P f q s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+1) (Pnx P) (rowFrontG2 d r u m v f) q' e /\
  q<=q'+2 /\ q'<=q+rowGrow d r u m /\ q+(m-u)*(P+3)<=q'+2 /\
  forall T,den (rowRuns d r u m v T) 0inf=obj (den T 0inf).
Proof.
 intros P G Q H. unfold rowGuardG2,rowGrow,rowFrontG2,rowRuns,afterPasses,midG in *. cbv zeta in G. fold P in G|-*.
 remember (m-u) as t eqn:Et.
 remember (savedCount d r u (u/2) t) as c eqn:Ec.
 destruct G as (R0 & R0' & L & Ok & Gd & [Len Tg] & Gk & Nv & Bg & Lo & Hi).
 assert (Lo64:64<=q) by (unfold Pnx in Lo;lia).
 pose proof (savedW_le d r u (u/2) t Gd) as Sv. rewrite <-Ec in Sv.
 destruct (gaps_G mg P f _ q s R0 L Tg Lo64 ltac:(rewrite Len;lia) ltac:(rewrite Len;exact Gk) H) as (e1 & E1 & M1).
 rewrite Len in M1.
 assert (Adj:gapAdjG f c<=1 /\ gapAdjG f c<=c) by (unfold gapAdjG;destruct c,(fst f);lia).
 pose proof (trainM_ok _ _ _ E1) as Run1.
 assert (Bg':botOKG2 P (match t with 0=>gapsG f c | S _=>(FE,3) end) v) by (destruct t;exact Bg).
 destruct (row_restG2_lo mg d r u t v (gapsG f c) (q+c-gapAdjG f c) e1 R0 R0' L Ok Gd Nv Bg'
   ltac:(fold P;lia) ltac:(fold P;lia) M1) as (o2 & l2 & e & q' & Run & M & W1 & W2 & W3 & D). fold P in M,W1,W2,W3,D. rewrite <-Ec in W3.
 do 3 eexists. exists q'.
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run)|].
 split;[destruct t;exact M|]. split;[lia|]. split;[lia|]. split;[lia|].
 intro T. rewrite trailRuns_den,markers,D. reflexivity.
Qed.
Theorem rows_linkG2_lo ws : forall mg P f lo hi q s,
 rowsOKG2 mg P f lo hi ws -> lo+2*length ws<=q<=hi -> stateG mg P f q s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+Z.of_nat (length ws)) (liftP (length ws) P) (rowsFrontG2 f ws) q' e /\
  q<=q'+2*length ws /\ q'<=q+rowsGrow ws /\ q+rowsLowG ws<=q'+2*length ws /\
  forall T,den (rowsRuns ws T) 0inf=obj (den T 0inf).
Proof.
 induction ws as [|[[[[d r] u] m] v] ws IH];intros mg P f lo hi q s G Q H.
 - exists (fun x:side=>x),0,s,q. cbn [length liftP rowsFrontG2 rowsGrow rowsRuns rowsLowG].
   split;[exact (trainM_ok _ _ _ (eq_refl:vtrain s []=Some s))|].
   split;[replace (mg+Z.of_nat 0)%Z with mg by lia;exact H|]. split;[lia|]. split;[lia|]. split;[lia|]. intro T. reflexivity.
 - cbn [rowsOKG2] in G. destruct G as (EP & G & Rest). subst P. cbn [length] in Q.
   destruct (row_linkG2_lo mg d r u m v f _ hi q s G ltac:(lia) H) as (o1 & l1 & e1 & q1 & Run1 & M1 & W1 & W1' & V1 & D1).
   destruct (IH _ _ _ _ _ q1 e1 Rest ltac:(lia) M1) as (o2 & l2 & e2 & q2 & Run2 & M2 & W2 & W2' & V2 & D2).
   exists (fun x:side=>o1 (o2 x)),(l1+l2),e2,q2. cbn [length liftP rowsFrontG2 rowsGrow rowsRuns rowsLowG].
   split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run2)|].
   split;[replace (mg+Z.of_nat (S (length ws)))%Z with (mg+1+Z.of_nat (length ws))%Z by lia;exact M2|].
   split;[lia|]. split;[lia|]. split;[lia|].
   intro T. rewrite D1,D2. reflexivity.
Qed.
Lemma mid_bot P f c t v : botOKG P (midG f c t) v -> botOKG2 P (midG f c t) v /\ botG2 (midG f c t) v=botG (midG f c t) v.
Proof. intro H. split;[exact (botOK_2 _ _ _ H)|exact (botG_2 _ _ _ H)]. Qed.
Lemma guard_2 mg d r u m v f lo hi :
 rowGuardG mg d r u m v f lo hi -> rowGuardG2 mg d r u m v f lo hi /\ rowFrontG2 d r u m v f=rowFrontG d r u m v f.
Proof.
 unfold rowGuardG,rowGuardG2,rowFrontG2,rowFrontG. cbv zeta. intros (A & B & C & D & E & F & G & H & I & J).
 destruct (mid_bot _ _ _ _ _ I) as [I2 E2]. split;[|exact E2].
 repeat (split;[assumption|]). exact J.
Qed.
Lemma slot_F1 P n G a g :
 botOKG P (FE,3) (n,G,a,Some g) -> P mod 4=0 ->
 botOKG2 P (F1,3) (n,G,a,Some g) /\ botG2 (F1,3) (n,G,a,Some g)=(match a with None=>FV | Some _=>F1 end,3).
Proof.
 unfold botOKG,botOKG2,botG2,botG. destruct a as [y|].
 - intros (_ & B) D4. split;[|reflexivity]. split;[right;split;[reflexivity|exact D4]|exact B].
 - intros (_ & B) _. split;[|reflexivity]. split;[right;reflexivity|exact B].
Qed.
Lemma guard_tie2 mg d r u v f lo hi :
 rOK mg -> rOK (mg+1) -> 128<=dP d -> pricesFit d r u (u/2) ->
 gapsOKG f (u/2) -> botOKG2 (dP d) (gapsG f (u/2)) v ->
 Pnx (dP d)+39<=lo -> hi+(u+3*dP d+10)+3<=limit (dP d) ->
 rowGuardG2 mg d r u u v f lo hi.
Proof.
 intros R0 R1 L Pf Gk Bg Lo Hi. unfold rowGuardG2,rowGrow. cbv zeta. rewrite Nat.sub_diag.
 change (savedCount d r u (u/2) 0) with (u/2).
 split;[exact R0|]. split;[exact R1|]. split;[exact L|]. split;[intro A;exfalso;lia|].
 split;[intros a A;exfalso;lia|]. split;[exact Pf|]. split;[exact Gk|]. split;[intro A;exfalso;lia|].
 split;[exact Bg|]. split;[exact Lo|].
 pose proof (Nat.Div0.mul_div_le u 2). lia.
Qed.
