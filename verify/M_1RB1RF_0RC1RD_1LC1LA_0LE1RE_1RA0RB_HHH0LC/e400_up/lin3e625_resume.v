From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e578_head lin3e614_lift lin3e223_place lin3e540_touch lin3e546_gate lin3e549_bounds lin3e582_flow lin3e615_root lin3e615_edit lin3e617_path lin3e41_tow lin3e529_join lin3e582_path lin3e261_pay lin3e281_clear lin3e280_gap.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e514_deficit lin3e555_age lin3e625_root lin3e615_cross.
Local Open Scope nat_scope.
Local Opaque upperP atDate resumeAt rootCall.
Lemma carried_head k u d ds row ss p :
 let Q:=callDate u in let r:=atDate k Q in
 let z:=zoneT (d::ds) (row::ss) [] in let w:=newRows (d::ds) (row::ss) r p in
 7<=k -> rootLimit k Q -> rootCall k u z -> dP d=upperP k ->
 shortPath d ds row ss r -> List.tl w<>[] ->
 resumeAt k (S u) w.
Proof.
 intros Q r z w K B H E A N. destruct row as [[[rs G] [g|]] [gf|]];try (destruct ds;contradiction).
 destruct ds as [|e ds];[exfalso;apply N;reflexivity|].
 destruct A as [((M & F & J) & _) _].
 unfold w,newRows. cbn [zoneT cleared]. unfold empty_row at 1.
 unfold coin at 1. cbn [payment brief]. rewrite <-J.
 unfold z in H. cbn [zoneT] in H. rewrite E in H |- *.
 exact (call_rest k u rs G g gf _ _ K H B).
Qed.
Lemma paid_route k u s p e z D C g j w v :
 7<=k -> rootLimit k (callDate u) -> rootCall k u s ->
 routeAt (upperP k) (atDate k (callDate u)) true p s false e z ->
 callers D (upstairs k) (ageBase k) (List.tl z) C g j w -> w<>[] ->
 resumeAt k (S u) (paidRows v z) /\
 callers D (upstairs k) (ageBase k) (List.tl (paidRows v z)) C g j (paidRows v w).
Proof.
 intros K B H T J N.
 destruct (paid_callers _ _ _ _ _ _ _ _ v J N) as [U Y].
 assert (R:resumeAt k (S u) z).
 { destruct (open_plan _ _ _ _ _ _ T) as (d & ds & row & ss & E & A & _ & Eq & _ & F).
   rewrite Eq in H. rewrite F in U |- *.
   exact (carried_head k u d ds row ss p K B H E A U). }
 destruct (resume_paid _ _ _ v R U) as [Rest Eq]. rewrite Eq. exact (conj Rest Y).
Qed.
