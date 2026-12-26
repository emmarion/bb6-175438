From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e41_tow lin3e570_row lin3e584_row lin3e626_kind lin3e631_shape lin3e636_base lin3e636_ports lin3e637_credit lin3e642_pay lin3e687_row lin3e756_wide lin3e763_chain lin3e780_age lin3e780_marker lin3e780_size lin3e781_clock lin3e781_domain lin3e781_fields lin3e781_test lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e221_loop lin3e570_row lin3e584_row lin3e636_ports lin3e636_base lin3e642_pay lin3e763_chain lin3e780_size lin3e756_wide lin3e687_row lin3e626_kind lin3e631_shape lin3e637_credit lin3b2_rle lin3e780_age lin3e780_marker lin3e781_clock lin3e781_domain lin3e781_fields lin3e781_test.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_plan.amount profile dP lin3e617_path.clockAt lin3e570_slots.keptAt.
Definition markerKind t := evenKind (earlyKind t).
Definition markerWidth k z t u :=
 let C:=Pnx (dP (profile k z)) in
 evenWidth (earlyKind t) (earlyWidth t u (dbAt k z)) (PEof C).
Definition onChild n t u z c :=
 let k:=level n in let d:=profile k (S z) in
 exists R w,suffix (markerKind t) (markerWidth k z t u)=den R 0inf /\
   readyChild d (prior k z) (markerKind t) (markerWidth k z t u) k w /\
   earlyClock n z R 1 w c.
Theorem early_handoff n t u g r z src :
 let k:=level n in let D:=leaders k (S z) in let d:=profile k (S z) in
 Wide n t u g r z Early src -> (priorAligned k z \/ priorTest k z) ->
 (exists c dst,src -[tm]->+ c /\ pricedOne n t u g r z c /\
   c -[tm]->+ dst /\ afterMarker n t u z dst /\ onChild n t u z dst) /\
 (z+7<=k -> visits n (S (length D)) (fun j=>visitDate D (j-1))
    (dP d) (rowIn d (prior k z)) (S (visits_left (k-7-z))) (earlyClock n z)).
Proof.
 intros k D d W G. pose proof (proj1 (proj2 W)) as L.
 assert (K:7<=k) by (unfold k,level;pose proof (proj1 (proj1 W));lia).
 split;[|exact (early_clock_visits n z K)].
 destruct (early_marker _ _ _ _ _ _ _ W (prior_guard _ _ K L G))
   as (c & dst & P & One & V & F).
 exists c,dst. split;[exact P|]. split;[exact One|]. split;[exact V|]. split;[exact F|].
 destruct F as (R & y & w & T & _ & _ & H & Shift).
 exists R,w. exact (conj T (conj H (early_alignment n z R 0 w dst K L Shift))).
Qed.
