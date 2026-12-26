From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e227_start lin3e41_tow lin3e476_step lin3e525_bridge lin3e525_depth lin3e540_entry lin3e548_count lin3e549_bounds lin3e550_first lin3e570_row lin3e584_plan lin3e584_row lin3e606_gate lin3e606_run lin3e607_prefix lin3e615_edit lin3e628_space lin3e687_row lin3e691_plan lin3e692_law lin3e693_space lin3e694_law lin3e763_chain lin3e779_back lin3e779_drive lin3e779_plan lin3e779_root lin3e780_bridge lin3e780_tip lin3e91_chain lin3e93_sweep lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e41_tow lin3e221_loop lin3e476_step lin3e570_row lin3e584_row lin3e584_plan lin3e550_first lin3e525_depth lin3e548_count lin3e606_gate lin3e607_prefix lin3e687_row lin3e691_plan lin3e91_chain lin3e628_space lin3e692_law lin3e693_space lin3e779_plan lin3e779_back lin3e779_root lin3e779_drive lin3e694_law lin3e763_chain lin3e615_edit lin3e525_bridge lin3e606_run lin3e540_entry lin3e227_start lin3e549_bounds lin3e780_bridge lin3e780_tip lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude amount lin3e642_pay.visits_left.
Local Opaque lin3e546_gate.rootLimit lin3e602_seed.measuredSeed LevelInv.
Local Opaque dbAt lin3e686_select.startDepth lin3e692_back.paidMarker.
Local Opaque lin3e694_back.paidOne.
Local Transparent LevelInv.
Definition pricedDrive n t u g r z dst :=
 let k:=level n in let Q:=driveDate z in let h:=askOne z in
 let p:=altitude k z in let e:=dbAt k z in
 exists f x w y R,
 f<=g /\ f mod 4=r /\ firstPrice k x /\ S h<=x /\
 ageReady k h (leaders k z) (dP (profile k z)) (rowIn (profile k z) (amount k z)) w /\
 cheapTip e w /\ receipt n Q p e t u f w y R /\
 freeAt n (Fb1R (S n)) R (S Q) (paidRows y w) dst.
Theorem priced_drive n t u gd rho src z :
 let k:=level n in
 LevelInv n t u gd rho src -> z+6<=k -> driveSize k z t u ->
 (Z.of_nat gd<=p4 (dbAt k z-1))%Z ->
 exists dst,src -[tm]->+ dst /\ pricedDrive n t u gd rho z dst.
Proof.
 intros k A L [H T] G.
 assert (K:7<=k) by (unfold k,level;pose proof (proj1 A);lia).
 destruct (marked_opening _ _ _ _ _ _ A) as (g & j & c0' & U0 & E & P & M).
 destruct (priced_plan n t u g j c0' z K L M H) as (x & X & Bound & B & row & w & D & V0 & Tip & Ready).
 fold k in X,B,D,V0,Ready.
 set (Q:=driveDate z) in *. change (callDate (askOne z)) with Q in D,V0.
 pose proof (proj2 (ceiling_count n Q ltac:(fold k;lia) B)) as Room.
 destruct (marked_run n (Fb1R (S n)) t u g 0 Q true (firstHeight k) (zStart k j)
   false (altitude k z) row c0' (fun _=>earlier_room n (0+Q-1) (S Q) ltac:(lia) Room) H D (proj2 M))
    as (f & s & F' & R' & Path & State).
 pose proof (Nat.le_trans _ _ _ F' U0) as F. pose proof (eq_trans R' E) as R.
 destruct (run_exact _ _ _ _ _ _ _ _ _ _ _ H State V0) as (c & Hit & Stop).
 pose proof (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ P Path) Hit) as Run.
 pose proof (earlier_room n _ _ (Nat.le_succ_diag_r _) Room) as U.
 pose proof (Z.le_trans _ _ _ (proj1 (Nat2Z.inj_le _ _) F) G) as V.
 assert (S0:earlyBand k z u) by (unfold earlyBand;unfold reserve_at in H;destruct t;lia).
 pose proof (early_scale k z u K L S0) as Scale.
 destruct t.
 - destruct u as [|a];[unfold reserve_at in H;lia|].
   assert (W:frozenScale (dbAt k z) a).
   { unfold frozenScale. unfold wide_scales4 in Scale. unfold reserve_at in H. lia. }
   destruct (keep_one _ _ _ _ _ _ _ _ _ U W V Stop) as (dst & y & Rt & Step & Back & End).
   exists dst. split;[exact (progress_trans _ _ _ _ Run Step)|].
   exists f,x,w,y,Rt. exact (conj F (conj R (conj X (conj Bound (conj Ready (conj Tip (conj Back End))))))).
 - destruct (keep_marker _ _ _ _ _ _ _ _ _ U Scale V Stop) as (dst & y & Rt & Step & Back & End).
   exists dst. split;[exact (progress_trans _ _ _ _ Run Step)|].
   exists f,x,w,y,Rt. exact (conj F (conj R (conj X (conj Bound (conj Ready (conj Tip (conj Back End))))))).
Qed.
