From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e257_forget lin3e41_tow lin3e551_read lin3e570_lift lin3e570_row lin3e584_plan lin3e584_row lin3e626_kind lin3e637_credit lin3e642_pay lin3e653_start lin3e655_edge lin3e666_tail lin3e687_row lin3e763_chain lin3e764_clock lin3e764_frame lin3e764_keep lin3e764_upper lin3e765_back lin3e767_back lin3e767_four lin3e767_rows lin3e780_size lin3e781_cap lin3e781_fields lin3e781_handoff lin3e783_cap lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e221_loop lin3e570_row lin3e570_lift lin3e584_plan lin3e584_row lin3e642_pay lin3e763_chain lin3e780_size lin3e687_row lin3e626_kind lin3e637_credit lin3b2_rle lin3e781_fields lin3e764_frame lin3e764_keep lin3e764_clock lin3e764_upper lin3e653_start lin3e655_edge lin3e781_handoff lin3e781_cap.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque amount profile dP lin3e617_path.clockAt lin3e570_slots.keptAt.
From L3 Require Import lin3e257_forget lin3e551_read lin3e666_tail lin3e765_back lin3e767_four lin3e767_back lin3e767_rows lin3e783_cap.
Local Open Scope nat_scope.
Local Opaque aboveRuns lin3e636_base.clockState runsZ.
Definition capSaved k t u j R s :=
 let z:=S j in let d:=profile k z in
 exists y w, suffix (markerKind t) (markerWidth k z t u)=den R 0inf /\
 payBand (earlyWidth t u (dbAt k z)) (PEof (Pnx (dP d))) y /\
 emptySlots (profile k (S z)) (prior k z) 1 (N.of_nat y) w [] /\
 readyChild (profile k (S z)) (prior k z) (markerKind t) (markerWidth k z t u) k w /\
 present d (amount k z) 10 s /\ phaseR (visible s)=1 /\ List.tl s=w.
Theorem cap_to_third n t u j c :
 let k:=level n in k=j+7 -> capTen n t u (S j) c -> aboveTests k j ->
 exists R s site dst, capSaved k t u j R s /\ lastTail k (k-7) R /\
 c -[tm]->+ site /\ pinnedZ j n (selectZ k j) R site /\
 c -[tm]->* dst /\ thirdStart n (aboveSaved k j (k-7-j) s R) dst.
Proof.
 intros k E (R & y & w & s & Tail & Pay & Empty & Ready & Clock & P & Phase & Tl & _) Tests.
 pose proof (carry_frame n j j 0 ltac:(fold k;lia) (le_n j)) as V.
 fold k in V,Clock,P,Tail,Pay,Empty,Ready.
 pose proof (ordinary_to_third n j 0 (runsZ (dP (profile k (S j))) s R) c
   ltac:(fold k;lia) Tests) as Finish. fold k in Finish.
 unfold selectZ,indexAge in *. replace (k-7-j) with 0 by lia.
 destruct (ordinary k j) as [m x]. destruct V as (L & U & _ & _ & Ret).
 pose proof (window_upper k j 0 _ _ m ltac:(lia) (window_length k j)
    (computed_second k ltac:(lia)) U) as M.
 assert (m=10) by (pose proof (left_enough 0);lia). subst m.
 destruct (Ret R s c Clock P) as (site & Visit & Pin).
 destruct (Finish (clock_flexible _ _ _ _ R 10 s c _ [] Clock eq_refl)) as (dst & Run & Out).
 exists R,s,site,dst. split.
 - exists y,w. exact (conj Tail (conj Pay (conj Empty (conj Ready (conj P (conj Phase Tl)))))).
 - split.
   + replace (k-7) with j by lia. exact (cap_tail k j t u R y Tail Pay).
   + unfold aboveSaved. rewrite Nat.add_0_r. exact (conj Visit (conj Pin (conj Run Out))).
Qed.
