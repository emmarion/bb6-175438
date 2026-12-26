From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e257_forget lin3e270_range lin3e299_loose lin3e41_tow lin3e551_read lin3e570_lift lin3e570_row lin3e572_start lin3e579_speed lin3e584_plan lin3e584_row lin3e592_limit lin3e626_kind lin3e636_base lin3e637_credit lin3e640_quiet lin3e640_stop lin3e642_fund lin3e642_pay lin3e685_cost lin3e686_pay lin3e687_link lin3e687_row lin3e756_wide lin3e763_chain lin3e779_clock lin3e780_size lin3e781_fields lin3e781_handoff lin3e781_test lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e221_loop lin3e570_row lin3e570_lift lin3e584_plan lin3e584_row lin3e636_base lin3e642_pay lin3e763_chain lin3e779_clock lin3e780_size lin3e756_wide lin3e687_row lin3e626_kind lin3e637_credit lin3b2_rle lin3e781_fields lin3e781_test lin3e781_handoff lin3e640_stop lin3e640_quiet lin3e257_forget lin3e551_read lin3e270_range lin3e592_limit lin3e642_fund lin3e685_cost lin3e686_pay lin3e687_link lin3e579_speed lin3e572_start lin3e299_loose.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque amount profile dP lin3e617_path.clockAt lin3e570_slots.keptAt.
Lemma capped_bill k z :
 7<=k -> k=z+6 -> rowFund (profile k z) (amount k z) 9.
Proof.
 intros K E. destruct (ready_all k z 0 K ltac:(lia) ltac:(lia)) as (C & _ & B).
 destruct (positive_row k z K ltac:(lia)) as (D & R & Q).
 assert (T:S (dh (profile k z))<=speed (rowIndex z)*3).
 { change (S (span k (rowIndex z))<=speed (rowIndex z)*3).
   destruct z as [|z];[lia|]. pose proof (speed_room z).
   unfold span,rowIndex in *. lia. }
 exact (use_full k z 10 D R eq_refl Q C T B
   (price_safe k z 0 10 K ltac:(lia) (le_n 10)) 9 (le_n 10)).
Qed.
Definition capTen n t u z dst :=
 let k:=level n in let d:=profile k z in let r:=amount k z in
 exists R y w s,
 suffix (markerKind t) (markerWidth k z t u)=den R 0inf /\
 payBand (earlyWidth t u (dbAt k z)) (PEof (Pnx (dP d))) y /\
 emptySlots (profile k (S z)) (prior k z) 1 (N.of_nat y) w [] /\
 readyChild (profile k (S z)) (prior k z) (markerKind t) (markerWidth k z t u) k w /\
 clockState n (leaders k z) (dP d) (rowIn d r) R 10 s dst /\
 present d r 10 s /\ phaseR (visible s)=1 /\ List.tl s=w /\
 (forall d' r' h v,~atTen d' r' h v s).
Theorem early_cap n t u g r z src :
 Wide n t u g r z Early src -> level n=z+6 ->
 exists dst,src -[tm]->+ dst /\ capTen n t u z dst.
Proof.
 intros W E. set (k:=level n) in *.
 assert (K:7<=k) by (unfold k,level;pose proof (proj1 (proj1 W));lia).
 destruct (proj1 (early_handoff n t u g r z src W (or_introl (cap_aligned k z E))))
   as (c & a & Run & _ & Move & (R & y & w & Tail & Band & Free & Armed & Shift) & _).
 destruct Shift as (q & (P & V & T) & Start).
 fold k in P,V,T,Start,Free.
 set (d:=profile k z) in *. set (b:=amount k z) in *.
 change (present d b 9 q) in P.
 assert (Phase:phaseR (visible q)=0) by (rewrite V;reflexivity).
 destruct (quiet_steps d b 9 1 q (fun i (J:9<=i<9+1)=>
      ltac:(replace i with 9 by lia;exact (capped_bill k z K E))) P ltac:(lia))
    as (s & Steps & Out & Keep & New).
 pose proof (proj1 (early_visits n z K ltac:(fold k;lia))) as Flat.
 destruct (Flat R 9 q a 1 false 0 s (left_enough _) (le_n 1) Start Steps) as (dst & Path & End).
 exists dst. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ Run Move) Path)|].
 exists R,y,w,s. split;[exact Tail|]. split;[exact Band|]. split;[exact Free|].
 split;[exact Armed|]. split;[exact End|]. split;[exact Out|]. split;[rewrite Phase in New;exact New|].
 split;[exact (eq_trans Keep T)|].
 intros d' r' h v (_ & _ & U & _).
 pose proof (proj1 (proj2 Free)) as F. rewrite Keep,T in U. rewrite U in F.
 unfold singleton,loose,visible in F. discriminate.
Qed.
