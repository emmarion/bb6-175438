From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e233_train lin3e242_fall lin3e242_limit lin3e306_contact lin3e306_descend lin3e306_gap lin3e41_tow lin3e42_fast lin3e520_gaps lin3e521_scale lin3e536_flow lin3e537_cross lin3e560_gap lin3e565_seed lin3e570_chain lin3e570_ready lin3e570_row lin3e572_start lin3e583_block lin3e583_four lin3e93_sweep lin3ex6_early lin3ex6u_c_h50_bridge lin3ex6u_c_h53_stack lin3ex6u_c_x03_u_h56_root lin3ex6u_c_x06_base lin3ex6u_c_x06_w_h52_tower lin3h05_origin lin3h09_side lin3h12_route lin3h15_e504_hist lin3h17_e512_turn lin3h17_e546_gate lin3h18_cycle lin3h22_values lin3h30_ladder lin3h52_chain lin3h52_tower lin3h53_stack lin3h56_fact lin3h56_five lin3h56_stack lin3r_rules lin3x03_pay lin3x15_pay lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e93_sweep lin3h05_origin lin3h09_side lin3h12_route lin3e560_gap lin3e233_train lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e536_flow lin3e521_scale lin3e306_gap lin3e242_limit lin3e242_fall lin3e306_contact lin3e520_gaps lin3e42_fast lin3h30_ladder lin3e537_cross lin3e20_zone lin3e223_place lin3h15_e504_hist lin3h17_e512_turn lin3h17_e546_gate lin3h22_values.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e42_fast.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3e583_four lin3e583_block lin3e570_row lin3e570_chain lin3e570_ready lin3e565_seed.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation routeAtD := lin3h12_route.routeAtD.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
From L3 Require Import lin3h53_stack lin3h56_fact lin3h56_five lin3h56_stack.
Local Notation z3 := lin3e233_train.z3.
Local Notation singleton := lin3e572_start.singleton.
Local Notation fresh := lin3e520_gaps.fresh.
Local Notation spacing := lin3e521_scale.spacing.
Local Notation dbHeight := lin3e521_scale.dbHeight.
Local Notation strongPrice := lin3e560_gap.strongPrice.
Local Notation narrowSeed := lin3e536_flow.narrowSeed.
Local Notation loneAdmission := lin3e537_cross.loneAdmission.
Local Notation initialBill := lin3e583_four.initialBill.
Local Notation present := lin3e570_row.present.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation amF ka := (fun u:nat=>@lin3h22_values.amountAt true ka u).
Local Notation amK ka := (@lin3h22_values.amountAt true ka 0).
Local Notation RLk := (@lin3h17_e546_gate.rootLimit true).
Local Notation readyK ka D := (@lin3h18_cycle.rowReady true ka D (@lin3h17_e512_turn.refund true ka (D-2))).
Local Notation rowK ka D z := (@lin3h52_chain.rowD true ka D z).
Local Notation matureLine := lin3x03_pay.anyLevel.
Definition lineOK (n:nat) (d2:ldat) (W:Z) (U K h N:nat) : Prop :=
 let ka:=level n in let D:=2*S (thirdDate h)+2 in
 7<=ka<=ka /\ (forall Q, Q<=2*D+3+16*N+1 -> roomAtO true n Q) /\
 RLk ka (2*(D+8*N)+3) /\ dP d2=Pnx (upperP ka) /\ rowRect d2 W (amF ka) U K /\
 8+4*(h+N+2)<=U /\ 4+2*(h+N+2)<=K.
Theorem irr_coverD n d2 W U K FbN tail (l:rowsT) P0 f0 u0 h M c z y0 t a p y mid :
 let ka:=level n in let N:=cnt l M in let D:=2*S (thirdDate h)+2 in
 lineOK n d2 W U K h N -> readyK ka D ->
 overRow d2 (amK ka) h z y0 -> stackOver l y0 t -> linkedC l P0 f0 u0 M ->
 botP l P0=Pnx (dP d2) ->
 (forall i, i<=N -> botF l f0 (botU l u0+i)=childClock d2 (amK ka) (h+i)) ->
 (38*p4 c<=Z.of_nat y)%Z ->
 lin3h09_side.irrFar n FbN a p y tail (2*D+3) (rowK ka D z) mid ->
 coveredD c P0 f0 (u0+M) u0 a p y t.
Proof.
 intros ka N D (K7 & Room & Lim & EP2 & R & HU & HK) Y O St Lk EP Ein Res Far.
 assert (HD:D=22+8*h) by (unfold D,thirdDate;lia).
 assert (RA:RegA (dP d2)) by exact (proj1 (proj2 R)).
 set (Nr:=2*D+3+16*N+1).
 pose proof (lin3ex6_early.far_coveredD n FbN tail (2*D+3) Nr a p y _ mid c ltac:(clear;lia) (Room Nr (le_n _)) Res Far) as C0.
 pose proof (cover_extD c _ _ (@due true ka) Nr (2*D+3) a p y _
   (fun u _=>eq_sym (lin3h52_chain.due_lineT ka u)) C0) as C1.
 assert (Sp:forall k, k<=4*N -> lin3x15_pay.anyDate ka (D+2*k)).
 { intros k Hk. exact I. }
 assert (E:forall k, k<=4*N -> rowIn d2 (amK ka) (thirdDate h+k)=@lin3h52_chain.amtD true ka (D+2*k)).
 { intros k Hk. unfold D. replace (2*S (thirdDate h)+2+2*k) with (2*S (thirdDate h+k)+2) by lia.
   rewrite lin3h52_tower.amt_call. symmetry.
   exact (lin3ex6u_c_h50_bridge.rect_input _ _ _ _ _ R (thirdDate h+k) ltac:(unfold thirdDate;lia)). }
 pose proof (@lin3ex6u_c_x03_u_h56_root.cover_rootD true ka c Nr (4*N) D (thirdDate h) (rowIn d2 (amK ka)) a p y z
   ltac:(lia) (lin3ex6u_c_x06_base.mature_origin ka ltac:(lia)) ltac:(lia) Sp
   ltac:(replace (2*(D+2*(4*N))+3) with (2*(D+8*N)+3) by lia;exact Lim) Y E ltac:(unfold Nr;lia) C1) as C2.
 fold ka in EP2. rewrite <-EP2 in C2.
 pose proof (cover_childD d2 (amK ka) c (thirdDate h+4*N) (h+N) h a p y z y0 RA
   ltac:(unfold thirdDate;lia) (lin3ex6u_c_h53_stack.rect_paidN _ _ _ _ _ (h+N) R ltac:(lia) ltac:(lia)) O C2) as C3.
 apply (stack_coverD l c P0 f0 u0 M y0 t a p y Lk St). rewrite EP. fold N.
 apply (cover_shiftD c _ (childClock d2 (amK ka)) (botF l f0) N h (botU l u0));[|exact C3].
 intros i Hi. symmetry. exact (Ein i Hi).
Qed.
Theorem irr_stackD n d2 W U K FbN tail (l:rowsT) P0 f0 u0 h q z y0 t a p y b e g v (mid:Q*tape) :
 let ka:=level n in let N:=cnt l q in let D:=2*S (thirdDate h)+2 in
 lineOK n d2 W U K h N -> readyK ka D ->
 overRow d2 (amK ka) h z y0 -> stackOver l y0 t -> linked l P0 f0 u0 q ->
 botP l P0=Pnx (dP d2) ->
 (forall i, i<N -> botF l f0 (botU l u0+i)=childClock d2 (amK ka) (h+i)) ->
 routeActionsD P0 f0 u0 q a p y t b e g v ->
 (38*p4 e<=Z.of_nat y)%Z ->
 lin3h09_side.irrFar n FbN a p y tail (2*D+3) (rowK ka D z) mid ->
 exists w y1 (dst:Q*tape), mid -[tm]->* dst /\
  lin3h09_side.irrFar n FbN b e g tail (2*(D+8*N)+3) (rowK ka (D+8*N) w) dst /\
  overRow d2 (amK ka) (h+N) w y1 /\ stackOver (moved l q) y1 v /\
  readyK ka (D+8*N) /\
  (Z.of_nat y-24*p4 e<=Z.of_nat g)%Z /\ g<=y.
Proof.
 intros ka N D (K7 & Room & Lim & EP2 & R & HU & HK) Y O St Lk EP Ein T Res Far.
 destruct (stack_chainD l P0 f0 u0 q y0 t a p y b e g v Lk St T) as (y1 & A & St1).
 rewrite EP in A. fold N in A.
 pose proof (actions_shiftD _ _ (childClock d2 (amK ka)) _ _ h _ _ _ _ _ _ _ _ Ein A) as A'.
 destruct (lin3ex6u_c_x06_w_h52_tower.tower_runG n FbN tail d2 W U K h N z y0 a p y b e g y1 mid K7
   (fun _=>Room (2*D+3+4*(4*N)-1) ltac:(lia)) Lim Y EP2 R ltac:(lia) ltac:(lia) O A' Res Far)
   as (w & dst & Run & Far2 & O2 & Y2 & Lo & Hi).
 exists w,y1,dst. exact (conj Run (conj Far2 (conj O2 (conj St1 (conj Y2 (conj Lo Hi)))))).
Qed.
Local Notation creditOf C x v p :=
 (Z.to_nat (lin3e242_fall.credit4 (PEof C) p (lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v))
    (lin3e306_contact.contact_mass C x (lin3e306_descend.left_gap C v)))).
Theorem irr_life n d2 W U K FbN tail (l:rowsT) dn rn h z y0 p y v (mid:Q*tape) :
 let ka:=level n in let P:=dP dn in let ef:=3+z3 (S (Pnx P)) (p+PEof P) in
 let N:=cnt l 9 in let D:=2*S (thirdDate h)+2 in
 lineOK n d2 W U K h N -> readyK ka D ->
 overRow d2 (amK ka) h z y0 -> stackOver l y0 (singleton P v) -> linkedC l P (rowIn dn rn) 0 9 ->
 botP l P=Pnx (dP d2) ->
 (forall i, i<=N -> botF l (rowIn dn rn) (botU l 0+i)=childClock d2 (amK ka) (h+i)) ->
 RegA P -> spacing P p -> loneAdmission dn rn -> initialBill dn rn -> routePaid dn rn 0 -> narrowSeed P v ->
 (38*p4 ef<=Z.of_nat y)%Z ->
 lin3h09_side.irrFar n FbN false (S p) y tail (2*D+3) (rowK ka D z) mid ->
 exists w y1 u g (dst:Q*tape), mid -[tm]->* dst /\
  lin3h09_side.irrFar n FbN false ef g tail (2*(D+8*N)+3) (rowK ka (D+8*N) w) dst /\
  overRow d2 (amK ka) (h+N) w y1 /\ stackOver (moved l 9++[(dn,rn,0)]) y1 (singleton (Pnx P) u) /\
  narrowSeed (Pnx P) u /\ readyK ka (D+8*N) /\
  (Z.of_nat y-24*p4 ef<=Z.of_nat g)%Z /\ g<=y.
Proof.
 intros ka P ef N D H Y O St Lk EP Ein R S0 A F L N0 Res Far.
 pose proof (irr_coverD n d2 W U K FbN tail l P (rowIn dn rn) 0 h 9 ef z y0 _ false (S p) y mid H Y O St Lk EP Ein Res Far) as C.
 destruct (route_nineD dn rn ef 9 p y v R S0 A F L ltac:(lia) (le_n _) N0 C) as (z' & u & g & N1 & O' & V).
 destruct (irr_stackD n d2 W U K FbN tail l P (rowIn dn rn) 0 h 9 z y0 _ false (S p) y false ef g z' mid
   H Y O St (linkedC_linked _ _ _ _ _ Lk) EP (fun i Hi=>Ein i ltac:(fold N;lia)) V Res Far)
   as (w & y1 & dst & Run & Far2 & O2 & St2 & Y2 & Lo & Hi).
 exists w,y1,u,g,dst. split;[exact Run|]. split;[exact Far2|]. split;[exact O2|].
 split;[exact (stack_snoc _ _ _ _ _ _ _ St2 O')|]. exact (conj N1 (conj Y2 (conj Lo Hi))).
Qed.
Theorem irr_touch n d2 W U K FbN tail (l:rowsT) dn rn h z y0 p y v (mid:Q*tape) :
 let ka:=level n in let P:=dP dn in let e1:=lin3e242_limit.finalSize (PEof P) p in
 let N:=cnt l 1 in let D:=2*S (thirdDate h)+2 in
 lineOK n d2 W U K h N -> readyK ka D ->
 overRow d2 (amK ka) h z y0 -> stackOver l y0 (singleton P v) -> linkedC l P (rowIn dn rn) 0 1 ->
 botP l P=Pnx (dP d2) ->
 (forall i, i<=N -> botF l (rowIn dn rn) (botU l 0+i)=childClock d2 (amK ka) (h+i)) ->
 RegA P -> spacing P p -> loneAdmission dn rn -> narrowSeed P v ->
 (38*p4 e1<=Z.of_nat y)%Z ->
 lin3h09_side.irrFar n FbN false (S p) y tail (2*D+3) (rowK ka D z) mid ->
 exists w y1 g (dst:Q*tape), mid -[tm]->* dst /\
  lin3h09_side.irrFar n FbN true e1 g tail (2*(D+8*N)+3) (rowK ka (D+8*N) w) dst /\
  overRow d2 (amK ka) (h+N) w y1 /\ stackOver (moved l 1) y1 (fresh (creditOf P rn v p)) /\
  strongPrice (dbHeight P p) (creditOf P rn v p) /\ present dn rn 1 (fresh (creditOf P rn v p)) /\
  readyK ka (D+8*N) /\
  (Z.of_nat y-24*p4 e1<=Z.of_nat g)%Z /\ g<=y.
Proof.
 intros ka P e1 N D H Y O St Lk EP Ein R S0 A N0 Res Far.
 pose proof (irr_coverD n d2 W U K FbN tail l P (rowIn dn rn) 0 h 1 e1 z y0 _ false (S p) y mid H Y O St Lk EP Ein Res Far) as C.
 destruct (row_contactD dn rn e1 1 p y v R S0 A N0 (le_n _) (le_n _) C) as (Pr & T0 & Pres).
 destruct (irr_stackD n d2 W U K FbN tail l P (rowIn dn rn) 0 h 1 z y0 _ false (S p) y true e1 _ _ mid
   H Y O St (linkedC_linked _ _ _ _ _ Lk) EP (fun i Hi=>Ein i ltac:(fold N;lia))
   (ex_intro _ true (ex_intro _ e1 (ex_intro _ _ (ex_intro _ _ (conj T0 (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))))))))
   Res Far) as (w & y1 & dst & Run & Far2 & O2 & St2 & Y2 & Lo & Hi).
 exists w,y1. eexists. exists dst. exact (conj Run (conj Far2 (conj O2 (conj St2 (conj Pr (conj Pres (conj Y2 (conj Lo Hi)))))))).
Qed.
