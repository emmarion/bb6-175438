From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e227_upper lin3e257_measured lin3e259_index lin3e34_tr lin3e41_tow lin3e504_hist lin3e525_plan lin3e548_count lin3e570_row lin3e573_order lin3e578_move lin3e594_prefix lin3e661_place lin3e669_align lin3e669_entry lin3e669_first lin3e669_origin lin3e669_place lin3e670_full lin3e670_initial lin3e671_law lin3e695_law lin3e696_last lin3e696_law lin3e716_empty lin3e716_fields lin3e716_rear lin3e716_seed lin3e720_land lin3e786_fields lin3e786_switch lin3e91_chain lin3e9_unit lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e34_tr lin3e41_tow lin3e227_upper lin3e570_row lin3e573_order lin3e594_prefix lin3e661_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale tollL.
From L3 Require Import lin3e716_rear lin3e221_loop lin3e257_measured lin3e259_index lin3e504_hist lin3e525_plan lin3e669_origin lin3e669_entry lin3e669_first lin3e669_place lin3e669_align lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e716_fields lin3e716_empty lin3e548_count lin3e578_move lin3e670_full lin3e670_initial lin3e695_law lin3e696_last lin3e696_law.
Local Open Scope nat_scope.
Local Opaque rootLen passGaps.
From L3 Require Import lin3e716_seed lin3e91_chain lin3e9_unit lin3e720_land lin3e786_switch lin3e786_fields.
Local Open Scope nat_scope.
Local Opaque slots secondOut rootBottom.
Definition first_dec k C : {rootFirst k C}+{~rootFirst k C}.
Proof.
 unfold rootFirst. cbv zeta.
 destruct (Z_le_dec (tollL (dP (lowD k 3))) (rowPrice (lowD k 3) (due k 0) C)).
 - left;left;assumption.
 - destruct (Nat.eq_dec (C mod 2) 1);
   destruct (Z_lt_dec (AP (dP (lowD k 3))) (rowPrice (lowD k 3) (due k 0) C));tauto.
Defined.
Definition full_dec k C : {rootFull k C}+{~rootFull k C} :=
 Z_le_dec (tollL (dP (lowD k 3))) (valueAt (lowD k 3) (due k 0) C (markerAt 2 C)).
Definition seedAt k U :=
 let C:=rootDate k in let j:=markerAt 2 C in
 let d:=lowD k 3 in let r:=due k 0 in let B:=rootBottom k U in
 if first_dec k C then (C,j,B)
 else if full_dec k C then (S C,j,paidRear d r C j B)
 else let '(_,G,_,b):=slots k C in (S C,S j,extraRear d r C j G b (secondOut k C U)).
Definition placed n U c :=
 let k:=level n in let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in
 exists u m B R z,seedAt k U=(u,m,B) /\ rootSeed k C u m B /\
 onRoot n R u z c /\ kept d r u m R z B.
Local Transparent rootBottom.
Theorem place_root n U c :
 let k:=level n in 7<=k -> atRoot n U c -> rootCase k (rootDate k) ->
 exists dst,c -[tm]->* dst /\ placed n U dst.
Proof.
 intros k K (Arr & Rear & _) Choice. set (C:=rootDate k) in *.
 pose proof (root_date k K) as F. fold C in F.
 set (d:=lowD k 3). set (r:=due k 0). set (j:=markerAt 2 C).
 destruct (landed_fields n C c _ K F Arr Rear)
   as (G & a & b & T & (Fields & Vis & Out) & I & At).
 fold k in Vis,Out. fold C in Out.
 set (B:=originalRear k G a b T).
 assert (E0:rootBottom k U=B).
 { unfold rootBottom. fold C. rewrite Vis,<-Out. reflexivity. }
 pose proof (root_kept d r C j G a b T I) as O.
 unfold placed,seedAt. fold k C j. rewrite E0.
 destruct (first_dec k C) as [X|NotFirst].
 { exists c. split;[apply evstep_refl|].
   exists C,j,B,T,[lvOf (dP d) (saved d r C j,G,a,b)]. split;[reflexivity|]. split;[|exact (conj At O)].
   exists G,a,b,T. split;[exact Fields|]. left. exact (conj X (conj eq_refl (conj eq_refl eq_refl))). }
 assert (Z0:0<C) by (pose proof (bottom_age k C K F);lia).
 pose proof (proj2 (ceiling_count n (C-1) ltac:(lia) (proj1 F (C-1) ltac:(lia)))) as Room.
 replace (S (C-1)) with C in Room by lia.
 pose proof (proj1 (bottom_ready k K)) as V.
 destruct (first_prefix k C K F) as (J & Size & New & Steps).
 destruct (full_dec k C) as [X|NoPay].
 - destruct (full_last _ _ K X) as [X1|[P E]];[contradiction|].
   pose proof P as Price. unfold rootPays in Price. rewrite E in Price,New,Steps.
   pose proof (install_any d r C j (proj1 V) I Size Steps Price) as Act.
   pose proof (root_split n T C _ c B [(passGaps d r C j,None,None)] At (proj2 O)) as Start.
   unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
   destruct (free_up n (Fb1R (S n)) B C _ _ c Room Start Act) as (dst & Run & End).
   exists dst. split;[exact (progress_evstep _ _ _ Run)|].
   exists (S C),j,(paidRear d r C j B),B,[installed d r C j].
   split;[reflexivity|]. split;[|exact (conj End (keep_paid d r C j B New))].
   exists G,a,b,T. split;[exact Fields|]. right. left.
   exact (conj P (conj E (conj eq_refl (conj eq_refl eq_refl)))).
 - assert (X:rootEmpty k C) by (destruct Choice as [D|[D|D]];[contradiction|contradiction|exact D]).
   rewrite Vis,<-Out. pose proof (phase_blank _ _ _ _ _ (proj1 Fields) (proj1 X)) as Eq. subst a.
   destruct (full_price d r C j V Size (proj2 X) (fun i L=>bottom_land k C C i K F (le_n _) L))
     as [Pay Next].
   destruct (extra_kept d r C j G b T (proj1 V) I Size Pay (proj1 (proj2 Fields)) Next)
      as (w & Act & Preserved).
   unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
   destruct (free_up n (Fb1R (S n)) T C _ _ c Room At Act) as (dst & Run & End).
   exists dst. split;[exact (progress_evstep _ _ _ Run)|].
   exists (S C),(S j),(extraRear d r C j G b T),T,w. split;[reflexivity|]. split;[|exact (conj End Preserved)].
   exists G,(@None N),b,T. split;[exact Fields|]. right. right.
   exact (conj X (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))).
Qed.
