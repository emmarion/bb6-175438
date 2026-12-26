From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e134_tok lin3e136_foldv lin3e137_cnt lin3e20_zone lin3e220_choice lin3e221_loop lin3e223_place lin3e223_token lin3e224_rear lin3e308_test lin3e35_kap lin3e368_origin lin3e395_band lin3e456_mar lin3e51_wakef lin3e699_guard lin3e699_pin lin3e700_space lin3e701_range lin3e705_end lin3e712_rest lin3e731_render lin3e787_stop lin3e83_law lin3e91_chain lin3e92_inv lin3e93_sweep lin3f01_guard lin3f01_site lin3f15_child lin3f16_gates lin3f16_price lin3h94_fold lin3i03_fold lin3i03_lead lin3i03_meter lin3i05_law lin3i08_pass lin3i16_three lin3r_rules lin3v04_band lin3v04_gain lin3v04_pass lin3v08_bill lin3v16_threew.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e712_rest lin3e134_tok lin3e137_cnt lin3e220_choice lin3e223_token lin3e223_place lin3e224_rear lin3e308_test lin3e368_origin lin3e92_inv lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop lin3e699_guard lin3e699_pin lin3f01_site lin3f01_guard lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits measured.
From L3 Require Import lin3e705_end lin3f01_site lin3f01_guard lin3e136_foldv lin3e731_render lin3e51_wakef lin3e699_guard lin3e712_rest lin3f15_child lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque previousGaps.
From L3 Require Import lin3e20_zone lin3e223_place lin3e456_mar lin3e705_end lin3f01_site lin3f01_guard lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law lin3i08_pass lin3h94_fold lin3i16_three lin3i03_meter lin3i03_lead lin3i03_fold lin3e731_render lin3e136_foldv lin3e51_wakef lin3f15_child lin3e220_choice lin3v04_pass lin3e93_sweep.
Local Open Scope nat_scope.
Theorem three_price n q s mm :
 let k:=level n in
 7<=k -> lastTurn k=q -> chooseStop k q=CrossThree ->
 carryData k (20+8*q+8) (S (S (3+2*q))) s mm ->
 let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in let p:=2*PK k+3 in
 let g:=N.of_nat (countM k (j+2) (2+S d)+3) in
 let cr:=N.of_nat (residueM k (j+2) (2+S d) (lowerGap k j d (bigToken s mm))) in
 lin3e105_skel.rN g=3 /\ (Z.of_N g<=64*p4 (upperP k))%Z /\
 bchk p cr=true /\ (p4 (upperP k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k))%Z /\
 lin3e105_skel.rN (cr-bneed p)=3.
Proof.
 intros k K7 Last Stop CD. subst q.
 assert (K:3<=k) by lia.
 pose proof (room_to_cross n K7) as Room. fold k in Room.
 destruct (turn_facts n _ Room) as (_ & J & E & _). fold k in J,E.
 pose proof (proj1 Room) as Fd.
 pose proof (lin3f16_gates.previous_gates k _ K7 eq_refl Fd) as G.
 destruct (lin3f16_price.carried_token k _ _ s mm K G CD) as (T & T3).
 pose proof (four_valid _ _ _ E) as V.
 pose proof (stop_exact k _ K7 eq_refl) as Test. rewrite Stop in Test.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test. destruct Test as (One & Pay & _).
 pose proof (proj1 Pay) as Two.
 assert (Low:(160*(1021*measured k (lastTurn k))<2^pK k)%Z).
 { unfold chooseStop in Stop. cbv zeta in Stop.
   repeat (match type of Stop with context[Z.leb ?x ?y]=>destruct (Z.leb_spec x y) end;
     try discriminate). lia. }
 assert (Def:(15*lin3e701_range.deficit k (firstIndex false (18+4*lastTurn k)+2) (2+S (3+2*(lastTurn k+2)))
   <=352*4^Z.of_nat (PK k))%Z).
 { destruct (lin3v04_band.pair_two_price k K7) as [Ex Y]. cbv zeta in Ex,Y.
   destruct (lin3v04_band.deficit_Y k (firstIndex false (18+4*lastTurn k)+2) (2+S (3+2*(lastTurn k+2))) K ltac:(lia) Ex) as (z & Z0 & U & H3 & H4). cbv zeta in H3,H4.
   rewrite H4. rewrite Z0 in Y. rewrite <-Y in Low.
   exact (lin3v04_band.edge_full _ _ z _ (proj1 (lin3e134_tok.A_big k ltac:(lia))) (lin3e134_tok.u_le k ltac:(lia)) U H3
     ltac:(lia)). }
 cbv zeta.
 set (j:=firstIndex false (18+4*lastTurn k)) in *. set (d:=3+2*(lastTurn k+2)) in *.
 assert (V2:valOKh k (j+2) (2+S d)) by (apply V;lia).
 destruct (lin3v04_gain.gain_res k (j+2) (S d) K V2 (proj2 Two)) as (G3 & _ & GU).
 destruct (lin3v08_bill.full_price k j d (bigToken s mm) K T T3 One Two V2 Def) as (Bc & Cr & Res).
 exact (conj G3 (conj (GU Def) (conj Bc (conj Cr Res)))).
Qed.
Theorem three_exit_pinch n q rear src :
 let m:=S n in let k:=level n in let d:=3+2*(q+2) in
 let h:=18+4*q+2 in let u:=turnsLeft m h in let b:=negb (Nat.even u) in
 k mod 4=2 -> 7<=k -> lastTurn k=q -> chooseStop k q=CrossThree -> lin3f01_guard.tailArith k q CrossThree ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> 4<=u ->
 tailSite n q rear CrossThree src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (mergedR (p4 (upperP k)) b (lin3e456_mar.sweep_size m+3*PK k+9+u*(PK k+3)+S d) 3)
   (den (trailRuns (previousGaps k q) rear)) dst.
Proof.
 intros m k d h u b K4 K7 Last Stop Ar Room Room2 U4 (h' & a & t & g & R & TD & Pay & At).
 set (p:=2*PK k+3).
 destruct (lin3i05_law.two_left n K4) as (Ev & Two). fold m in Ev,Two.
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 destruct (three_price n q s mm K7 Last Stop CD) as (Rg & Cg & Bc & Cr & Res).
 cbv zeta in Rg,Cg,Bc,Cr,Res. fold k in Rg,Cg,Bc,Cr,Res. fold d in Rg,Cg,Bc,Cr,Res,HR,Hg,Ht.
 set (j:=firstIndex false (18+4*q)) in *.
 set (w:=lowerGap k j d (bigToken s mm)) in *.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 replace (S (S (18+4*q))) with h in Hh by (unfold h;lia).
 subst h' t.
 change (S (2+d)) with (2+S d) in Hg. rewrite <-Hg in Rg,Cg.
 assert (HI:den R 0inf=itemV (Bword (PK k) (N.of_nat (residueM k (j+2) (2+S d) w))) (den O 0inf)).
 { rewrite HR. exact (older_item k _ O). }
 rewrite Ea in At.
 pose proof (lin3v16_threew.three_pinch_word n q (Fb1R m) g _ R O src Ev Two Room Room2 Stop Ar U4 Pay Cg Rg Bc Cr HI At) as T.
 cbv zeta in T. fold k m in T. fold p in Res. fold p in T. rewrite Res in T. exact T.
Qed.
Theorem three_exit_fold n q rear src :
 let m:=S n in let k:=level n in let d:=3+2*(q+2) in
 let h:=18+4*q+2 in let u:=turnsLeft m h in let b:=Nat.even u in
 k mod 4=3 -> 7<=k -> lastTurn k=q -> chooseStop k q=CrossThree -> lin3f01_guard.tailArith k q CrossThree ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> 4<=u ->
 tailSite n q rear CrossThree src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3e395_band.initial_width m (Fb1R m)) m
   (mergedR (p4 (upperP k)) b (3*PK k+10+u*(PK k+3)+S d) 3)
   (den (trailRuns (previousGaps k q) rear)) dst.
Proof.
 intros m k d h u b K4 K7 Last Stop Ar Room Room2 U4 (h' & a & t & g & R & TD & Pay & At).
 set (p:=2*PK k+3).
 destruct (three_left n K4) as (Ev & One). fold m in Ev,One.
 destruct (turn_facts n q Room) as (_ & J & _ & I0 & _). fold k in J,I0.
 destruct (index_facts k (18+4*q) 2 I0) as (_ & A4 & Xa & _ & _).
 fold h in A4,Xa.
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 destruct (three_price n q s mm K7 Last Stop CD) as (Rg & Cg & Bc & Cr & Res).
 cbv zeta in Rg,Cg,Bc,Cr,Res. fold k in Rg,Cg,Bc,Cr,Res. fold d in Rg,Cg,Bc,Cr,Res,HR,Hg,Ht.
 set (j:=firstIndex false (18+4*q)) in *.
 set (w:=lowerGap k j d (bigToken s mm)) in *.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 replace (S (S (18+4*q))) with h in Hh by (unfold h;lia).
 subst h' t.
 change (S (2+d)) with (2+S d) in Hg. rewrite <-Hg in Rg,Cg.
 assert (N0:2*h+4<=cntA m false) by (unfold h;lia).
 rewrite <-Ea in Xa.
 destruct (met_final_foldO false n (Fb1R m) h a (S d) g R src Ev One Xa N0 At) as (c2 & R2 & F).
 destruct (met_pass_frontO false n (Fb1R m) h a (S d) g R c2 Ev One F) as (mid & R3 & Fr).
 assert (HI:den R 0inf=itemV (Bword (PK k) (N.of_nat (residueM k (j+2) (2+S d) w))) (den O 0inf)).
 { rewrite HR. exact (older_item k _ O). }
 set (Qe:=fun e:sst=>mergedR (p4 (upperP k)) b (3*PK k+10+u*(PK k+3)+S d) 3 e).
 assert (St:forall s0,frontP m (Fb1R m) s0 -> exists ob len e,StepM s0 ob len e /\ Qe e /\
   den (rearRunsO false n h a (S d) g R) 0inf=ob (den O 0inf)).
 { intros s0 F0. rewrite Ea. unfold Qe.
   pose proof (lin3v16_threew.three_trailS n q (Fb1R m) g _ R O Ev One Room Room2 Stop Ar U4 Pay Cg Rg Bc Cr HI s0 F0) as T.
   cbv zeta in T. fold k in T. fold p in Res. fold p in T. rewrite Res in T. exact T. }
 destruct (met_step _ m (frontP m (Fb1R m)) Qe _ (den O) mid St Fr) as (dst & R4 & Md).
 exists dst.
 split;[exact (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ R2 R3) R4)|exact Md].
Qed.
