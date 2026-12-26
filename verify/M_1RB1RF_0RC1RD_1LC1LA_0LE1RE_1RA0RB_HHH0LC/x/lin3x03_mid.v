From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e20_zone lin3e221_loop lin3e223_place lin3e226_space lin3e227_upper lin3e257_budget lin3e41_fin lin3e41_tow lin3e512_turn lin3e51_wakef lin3e525_tick lin3e572_start lin3e584_row lin3e626_kind lin3e739_pay lin3f27_fold lin3h05_origin lin3h100_zone lin3h17_e512_turn lin3h17_e546_gate lin3h22_values lin3h53_stack lin3h68_root lin3h92_meter lin3i25_sizes lin3i27_grow lin3i31_tower lin3i36_line lin3i36_visit lin3i37_bridge lin3i38_kept lin3i41_tenf lin3i42_end lin3r_rules lin3x03_quiet lin3x03_root lin3x03_site.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e51_wakef lin3e221_loop lin3e223_place lin3h05_origin lin3e512_turn lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e226_space lin3e525_tick lin3h17_e512_turn lin3h17_e546_gate lin3h22_values.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation rowsT := lin3h53_stack.rowsT.
Local Notation stackV := lin3i36_visit.stackV.
Local Notation visitsV := lin3i36_visit.visitsV.
Local Notation callV := lin3i36_line.callV.
Local Notation rowsOf := lin3i36_line.rowsOf.
Local Notation tcnt := lin3i37_bridge.tcnt.
Local Notation tieOK := lin3i37_bridge.tieOK.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation irrTenF := lin3i41_tenf.irrTenF.
Local Notation rowP := lin3i25_sizes.rowP.
Local Open Scope nat_scope.
Local Opaque lin3h22_values.amountAt.
Local Notation profile := lin3e584_row.profile.
Local Notation farX := lin3i25_sizes.farX.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation tieRows := lin3i42_end.tieRows.
Local Notation presentAll := lin3i42_end.presentAll.
Local Notation liftP := lin3f27_fold.liftP.
Definition cutDate (m t0:nat) : nat := 2*((2*m+4)+2)+t0.
Definition cutRow (n m t0:nat) : lin3e257_budget.fields :=
 @lin3x03_quiet.quietRow true (level n) (2*((2*m+4)+2)) (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund true (level n) (2*m+4))) t0.
Definition lineMidC n CR v0 j (RowsP:list lin3f27_fold.rowD->Prop) : Prop :=
 let ka:=level n in let z:=ka-7 in let T:=dP (profile ka (S z)) in let Cc:=Pnx T in
 let e:=exitSize n in let C:=Pnx (lin3e223_place.upperP ka) in let f:=farX e C (ka-4) in let M:=ka-6 in
 forall (FbN:N) kd v (c:Q*tape),
  c0 -[tm]->+ c ->
  2*rowP C (S (S M))+9<=2+v+f -> 2+v+f+5<=rowP C (S (S (S M))) ->
  irrTenF n (lin3e41_fin.d3K ka j j 0) (dscG ka) FbN M kd (2+v+f) c ->
  exists ws l P0 zn (R:list run) (c1:Q*tape) gs y g u s p,
   c -[tm]->+ c1 /\
   lin3x03_site.atRefusalC n CR v0 FbN ws (runsZ P0 zn R) c1 /\ presentAll P0 l zn /\
   RowsP (ws++tieRows l zn) /\ liftP (length l) P0=T /\
   skipn (length l) zn=(gs++[lin3e525_tick.sixGap T],Some y,Some g)::lin3e572_start.singleton Cc u /\ length gs=5 /\
   Forall (lin3h100_zone.between T T) gs /\ lin3h100_zone.between T (2*T+6) y /\
   (lin3e105_skel.rN y=1 \/ lin3e105_skel.rN y=3) /\
   lin3e51_wakef.bchk (2*T+3) g=true /\ lin3h100_zone.between T (Pnx T) (g-lin3e51_wakef.bneed (2*T+3)) /\
   lin3e105_skel.rN (g-lin3e51_wakef.bneed (2*T+3))=3 /\
   lin3e739_pay.looseBand Cc (Z.to_N (u-lin3e227_upper.tollL Cc)) /\
   lin3e626_kind.suffix s p=den R 0inf /\ (forall one,s<>lin3e626_kind.Swept one) /\
   Cc+(2+v+f)<=p<=Cc+(2+v+f)+2.
Definition midOrbitC n m t0 j (lc lt:rowsT) (qs:list nat) (hc P:nat) (g:nat->Z) (ws:list lin3f27_fold.rowD) : Prop :=
 let ka:=level n in let M:=ka-6 in let d2:=lin3e41_fin.d3K ka j j 0 in
 let amK:=@lin3h22_values.amountAt true ka 0 in let C:=Pnx (lin3e223_place.upperP ka) in
 let h:=hc+tcnt lt qs in
 lin3h53_stack.moved (lin3i27_grow.rowsUp n d2 (dscG ka) 0 (S M)) 10=lc++lt /\
 lin3i36_line.aligned ((d2,amK,13*4^(S M)-3)::lc) hc /\
 lin3i38_kept.topP C ((d2,amK)::rowsOf lc)=P /\ P=rowP C (S (length lc)) /\ length lc+length lt=S M /\
 0<tcnt lt qs /\
 (forall FbN,visitsV P g h (stackV (callV n FbN) ((d2,amK)::rowsOf lc))) /\
 tieOK lt qs P g hc /\
 t0<=3 /\ Nat.even t0=true /\
 (forall Q,Q<cutDate m t0 -> @rootLimit true ka Q) /\
 (forall Q,Q<cutDate m t0 -> lin3h05_origin.roomAtO true n Q) /\
 ~ @rootLimit true ka (cutDate m t0) /\
 lin3h68_root.rootFirstL true ka (cutDate m t0) /\
 cutDate m t0<lin3h92_meter.lastTurnL ka /\
 lin3i38_kept.cutsK C (lin3i36_line.callG n) ((d2,amK)::rowsOf lc) h m m ws.
Definition lineMidV n CR v0 j (RowsP:list lin3f27_fold.rowD->Prop) : Prop :=
 let ka:=level n in let z:=ka-7 in let T:=dP (profile ka (S z)) in let Cc:=Pnx T in
 let e:=exitSize n in let C:=Pnx (lin3e223_place.upperP ka) in let f:=farX e C (ka-4) in let M:=ka-6 in
 forall (FbN:N) kd v (c:Q*tape),
  c0 -[tm]->+ c ->
  2*rowP C (S (S M))+9<=2+v+f -> 2+v+f+5<=rowP C (S (S (S M))) ->
  irrTenF n (lin3e41_fin.d3K ka j j 0) (dscG ka) FbN M kd (2+v+f) c ->
  exists ws l P0 zn (R:list run) (c1:Q*tape) gs y g u s p,
   c -[tm]->+ c1 /\
   lin3x03_root.atRefusalV n CR v0 FbN ws (runsZ P0 zn R) c1 /\ presentAll P0 l zn /\
   RowsP (ws++tieRows l zn) /\ liftP (length l) P0=T /\
   skipn (length l) zn=(gs++[lin3e525_tick.sixGap T],Some y,Some g)::lin3e572_start.singleton Cc u /\ length gs=5 /\
   Forall (lin3h100_zone.between T T) gs /\ lin3h100_zone.between T (2*T+6) y /\
   (lin3e105_skel.rN y=1 \/ lin3e105_skel.rN y=3) /\
   lin3e51_wakef.bchk (2*T+3) g=true /\ lin3h100_zone.between T (Pnx T) (g-lin3e51_wakef.bneed (2*T+3)) /\
   lin3e105_skel.rN (g-lin3e51_wakef.bneed (2*T+3))=3 /\
   lin3e739_pay.looseBand Cc (Z.to_N (u-lin3e227_upper.tollL Cc)) /\
   lin3e626_kind.suffix s p=den R 0inf /\ (forall one,s<>lin3e626_kind.Swept one) /\
   Cc+(2+v+f)<=p<=Cc+(2+v+f)+2.
Definition midOrbitV n m t0 j (lc lt:rowsT) (qs:list nat) (hc P:nat) (g:nat->Z) (ws:list lin3f27_fold.rowD) : Prop :=
 let ka:=level n in let M:=ka-6 in let d2:=lin3e41_fin.d3K ka j j 0 in
 let amK:=@lin3h22_values.amountAt true ka 0 in let C:=Pnx (lin3e223_place.upperP ka) in
 let h:=hc+tcnt lt qs in
 lin3h53_stack.moved (lin3i27_grow.rowsUp n d2 (dscG ka) 0 (S M)) 10=lc++lt /\
 lin3i36_line.aligned ((d2,amK,13*4^(S M)-3)::lc) hc /\
 lin3i38_kept.topP C ((d2,amK)::rowsOf lc)=P /\ P=rowP C (S (length lc)) /\ length lc+length lt=S M /\
 0<tcnt lt qs /\
 (forall FbN,visitsV P g h (stackV (callV n FbN) ((d2,amK)::rowsOf lc))) /\
 tieOK lt qs P g hc /\
 t0<=3 /\
 (forall Q,Q<cutDate m t0 -> @rootLimit true ka Q) /\
 (forall Q,Q<cutDate m t0 -> lin3h05_origin.roomAtO true n Q) /\
 ~ @rootLimit true ka (cutDate m t0) /\
 lin3h68_root.rootFirstL true ka (cutDate m t0) /\
 cutDate m t0<lin3h92_meter.lastTurnL ka /\
 lin3i38_kept.cutsK C (lin3i36_line.callG n) ((d2,amK)::rowsOf lc) h m m ws.
