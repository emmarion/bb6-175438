(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import e110_to_h08_path e184_to_e227_upper e20_to_ex5_tie e227_to_e335_child e232_to_e493_land e235_to_e538_residue e239_to_e506_start
 e246_to_h10_exit e252_to_e391_range e259_to_i38_budget e27_to_e38_up e343_to_e695_law e445_to_i49_final e499_to_e512_hit e544_to_h24_row
 e558_to_h89_step e650_to_xv4_visit e678_to_e716_rear e74_to_e196_spill.
From L3 Require lin3e289_clock.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e307_lag.
Import lin3e41_tow lin3e263_age lin3e221_loop lin3e283_live lin3e283_request lin3e257_measured lin3e284_shelf lin3e307_dates.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e283_scheme.rows_at lin3e227_relay.balanceAt lin3e255_base.TowerAt.
Lemma set_lag n N l Rt v f p m A b Q top c k j :
 let d:=lowD (level n) v in let ds:=shelf d f p m in
 TowD ds -> DatedInv n N l Rt ds A (delayed A b m k) Q top c ->
 DatedInv n N l Rt ds A (delayed A b m j) Q top c.
Proof.
 intros d ds H [T R].
 refine (enter_dated n N l Rt _ _ _ _ _ A _ Q top c H _ R).
 exact (shift_schedule ds _ Q top (established A 1 b) (S m) k j (shelf_length d f p m) T).
Qed.
End lin3e307_lag.

Module lin3e312_dates.
Import lin3e259_index lin3e264_layout lin3e283_request lin3e284_shelf lin3e284_period lin3e289_lower lin3e307_dates lin3e289_clock.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem aligned_cycle A b m s q : q<cycle_length m ->
 lin3e289_lower.synced (S m) (delayed A b m s) (cycle_at b m s) q.
Proof.
 intro H. unfold cycle_at,cycle_length in *.
 replace (s*4^S (S m)) with (s*4*4^S m) by (rewrite (Nat.pow_succ_r' 4 (S m));ring).
 apply sync_date. unfold clockAt. rewrite Nat.mod_mul by lia. exact H.
Qed.
Lemma next_due b m s q : q<cycle_length m ->
 cycle_at b m s + q <= due m b s.
Proof.
 intro B. pose proof (cycle_at_due b m s) as E.
 unfold cycle_at in *. rewrite Nat.mul_succ_l in E. lia.
Qed.
Lemma entry_count b m k : m<=extraCount b (cycle_at b m (S k)).
Proof.
 rewrite cycle_at_due. pose proof (due_capacity m b k). lia.
Qed.
End lin3e312_dates.

Module lin3xi2_seed.
(* The definitions of lin3e787_seed with the bottom under the root row a variable. *)
Import Individual62 lin3r_rules lin3e34_tr lin3e41_tow lin3e227_upper lin3e570_row lin3e573_order lin3e594_prefix lin3e661_place lin3e716_rear
 lin3e221_loop lin3e257_measured lin3e259_index lin3e504_hist lin3e525_plan lin3e669_origin lin3e669_entry lin3e669_first lin3e669_place
 lin3e669_align lin3e671_law lin3e716_fields lin3e716_empty lin3e548_count lin3e578_move lin3e670_full lin3e670_initial lin3e695_law lin3e696_last
 lin3e696_law lin3e716_seed lin3e91_chain lin3e9_unit lin3e720_land lin3e786_switch lin3e786_fields.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale tollL rootDate rootLen passGaps slots.
Definition atRootB n U dst := let k:=level n in let C:=rootDate k in lin3e786_clock.arrived n C U dst /\ secondRear k C U /\ True.
Definition bottomB k U := let C:=rootDate k in let '(_,G,a,b):=slots k C in originalRear k G a b U.
Definition seedB k U :=
 let C:=rootDate k in let j:=markerAt 2 C in
 let d:=lowD k 3 in let r:=due k 0 in let B:=bottomB k U in
 if lin3e787_seed.first_dec k C then (C,j,B)
 else if lin3e787_seed.full_dec k C then (S C,j,paidRear d r C j B)
 else let '(_,G,_,b):=slots k C in (S C,S j,extraRear d r C j G b (U)).
Definition placedB n U c :=
 let k:=level n in let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in
 exists u m B R z,seedB k U=(u,m,B) /\ rootSeed k C u m B /\
 onRoot n R u z c /\ kept d r u m R z B.
Theorem place_rootB n U c :
 let k:=level n in 6<=k -> atRootB n U c -> rootCase k (rootDate k) ->
 exists dst,c -[tm]->* dst /\ placedB n U dst.
Proof.
 intros k K (Arr & Rear & _) Choice. set (C:=rootDate k) in *.
 pose proof (root_date k K) as F. fold C in F.
 set (d:=lowD k 3). set (r:=due k 0). set (j:=markerAt 2 C).
 destruct (landed_fields n C c _ K F Arr Rear)
   as (G & a & b & T & (Fields & Vis & Out) & I & At).
 fold k in Vis,Out. fold C in Out.
 set (B:=originalRear k G a b T).
 assert (E0:bottomB k U=B).
 { unfold bottomB. fold C. rewrite Vis,<-Out. reflexivity. }
 pose proof (root_kept d r C j G a b T I) as O.
 unfold placedB,seedB. fold k C j. rewrite E0.
 destruct (lin3e787_seed.first_dec k C) as [X|NotFirst].
 { exists c. split;[apply evstep_refl|].
   exists C,j,B,T,[lvOf (dP d) (saved d r C j,G,a,b)]. split;[reflexivity|]. split;[|exact (conj At O)].
   exists G,a,b,T. split;[exact Fields|]. left. exact (conj X (conj eq_refl (conj eq_refl eq_refl))). }
 assert (Z0:0<C) by (pose proof (bottom_age k C K F);lia).
 pose proof (proj2 (ceiling_count n (C-1) ltac:(lia) (proj1 F (C-1) ltac:(lia)))) as Room.
 replace (S (C-1)) with C in Room by lia.
 pose proof (proj1 (bottom_ready k K)) as V.
 destruct (first_prefix k C K F) as (J & Size & New & Steps).
 destruct (lin3e787_seed.full_dec k C) as [X|NoPay].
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
End lin3xi2_seed.
