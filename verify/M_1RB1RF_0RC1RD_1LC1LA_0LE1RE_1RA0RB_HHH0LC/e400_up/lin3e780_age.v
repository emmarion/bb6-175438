From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e41_tow lin3e476_step lin3e520_gaps lin3e549_bounds lin3e570_lift lin3e570_row lin3e584_plan lin3e584_row lin3e617_path lin3e628_space lin3e629_resume lin3e636_base lin3e636_ports lin3e642_pay lin3e687_row lin3e691_plan lin3e692_law lin3e756_wide lin3e763_chain lin3e779_back lin3e779_clock lin3e779_plan lin3e779_stock lin3e780_cap lin3e780_drive lin3e91_chain lin3e93_sweep lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e41_tow lin3e221_loop lin3e476_step lin3e570_row lin3e584_row lin3e584_plan lin3e642_pay lin3e687_row lin3e691_plan lin3e91_chain lin3e628_space lin3e692_law lin3e779_plan lin3e779_back lin3e763_chain lin3e617_path lin3e549_bounds lin3e756_wide lin3e520_gaps lin3e629_resume lin3e636_base lin3e636_ports lin3e779_stock lin3e779_clock lin3e570_lift lin3e780_drive lin3e780_cap lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude amount visits_left.
Local Opaque lin3e546_gate.rootLimit lin3e602_seed.measuredSeed lin3e606_gate.LevelInv.
Local Opaque dbAt lin3e686_select.startDepth lin3e692_back.paidMarker.
Local Opaque lin3e694_back.paidOne.
Local Transparent lin3e606_gate.LevelInv.
Definition pricedOne n t u gd rho z dst :=
 let k:=level n in let Q:=driveDate z in let D:=leaders k z in
 let d:=profile k z in let p:=altitude k z in let e:=dbAt k z in
 exists f w y R,f<=gd /\ f mod 4=rho /\
 receipt n Q p e t u f w y R /\ (p4 (S (u+e))<=Z.of_nat y<=8192*p4 (S (u+e)))%Z /\
 emptySlots d (amount k z) 1 (N.of_nat y) (lin3e520_gaps.fresh (y+2)) nil /\
 clockState n D (dP d) (rowIn d (amount k z)) R 1 (lin3e520_gaps.fresh (y+2)) dst.
Theorem priced_restart n t u gd rho z c :
 let k:=level n in
 7<=k -> z+6<=k -> 11<=u -> wide_scales4 (dbAt k z) u -> pricedDrive n t u gd rho z c ->
 exists dst,c -[tm]->+ dst /\ pricedOne n t u gd rho z dst.
Proof.
 intros k K L U Scale (f & x & w & y & R & F & E & X & Bound & [Clock Rows] & Tip & Bill & Free).
 fold k in X,Clock,Rows,Bill,Tip.
 destruct (Rows y) as [Start Call].
 set (D:=leaders k z) in *.
 rewrite Clock in Start,Bound.
 assert (Date:driveDate z=callDate (clockAt D 1-1)).
 { rewrite <-Clock. replace (S (askOne z)-1) with (askOne z) by lia. reflexivity. }
 rewrite Date in Free.
 destruct (resume_root n (Fb1R (S n)) R D (dP (profile k z))
   (rowIn (profile k z) (amount k z)) 0 _ x _ c K X Bound Start Call Free)
   as (dst & Run & Out).
 assert (U1:1<=u) by lia.
 pose proof (receipt_floor _ _ _ _ _ _ _ _ _ _ U1 Bill) as Paid.
 pose proof (receipt_ceiling _ _ _ _ _ _ _ _ _ _ U Scale Tip Bill) as Cap.
 assert (U2:2<=u) by lia.
 exists dst. split;[exact Run|]. exists f,w,y,R.
 exact (conj F (conj E (conj Bill (conj (conj Paid Cap) (conj (receipt_slots k z u y K L U2 Paid) Out))))).
Qed.
Theorem early_band n t u g r z src :
 let k:=level n in let D:=leaders k z in let d:=profile k z in let f:=rowIn d (amount k z) in
 Wide n t u g r z Early src ->
 visits n (S (length D)) (visitDate D) (dP d) f (visits_left (k-6-z)) (clockState n D (dP d) f) /\
 exists dst,src -[tm]->+ dst /\ pricedOne n t u g r z dst.
Proof.
 intros k D d f [A [L [[H T] G]]].
 assert (K:7<=k) by (unfold k,level;pose proof (proj1 A);lia).
 assert (U:11<=u) by (unfold reserve_at in H;destruct t;lia).
 fold k in H,T. assert (S0:earlyBand k z u) by (unfold earlyBand;unfold reserve_at in H;destruct t;lia).
 pose proof (early_scale k z u K L S0) as Scale.
 split;[exact (early_visits n z K L)|].
 destruct (priced_drive n t u g r src z A L (conj H T) G) as (c & Run & Paid).
 destruct (priced_restart n t u g r z c K L U Scale Paid) as (dst & Step & State).
 exists dst. exact (conj (progress_trans _ _ _ _ Run Step) State).
Qed.
