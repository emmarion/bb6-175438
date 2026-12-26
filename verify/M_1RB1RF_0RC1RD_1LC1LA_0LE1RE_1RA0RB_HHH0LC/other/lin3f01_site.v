From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e20_zone lin3e220_choice lin3e221_blocks lin3e221_full lin3e221_loop lin3e222_pair lin3e223_cycle lin3e223_place lin3e223_token lin3e224_class lin3e224_rear lin3e308_gate lin3e308_test lin3e35_kap lin3e368_origin lin3e36_res lin3e36_resK lin3e37_lean lin3e449_law lin3e450_amount lin3e450_trail lin3e502_date lin3e525_relay lin3e526_path lin3e548_count lin3e699_bound lin3e699_guard lin3e700_space lin3e703_balance lin3e703_open lin3e704_hidden lin3e704_size lin3e712_rest lin3e787_after lin3e787_pair lin3e787_shift lin3e787_site lin3e787_stop lin3e787_visit lin3e83_law lin3e91_chain lin3e92_crossz lin3e92_inv lin3e96_ind lin3e9_inv lin3f01_enter lin3f01_trail lin3k_phi lin3r_round lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3b2_rle lin3e9_inv lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place lin3e525_relay lin3e526_path lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e502_date lin3e700_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e223_cycle lin3e224_rear lin3e91_chain lin3e699_guard lin3e699_bound lin3e712_rest lin3e787_visit.
Local Open Scope nat_scope.
Local Opaque lastTurn lastRear previousGaps.
From L3 Require Import lin3e221_blocks lin3e787_shift lin3e787_stop lin3e787_pair.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll pairSite beforeShift.
From L3 Require Import lin3e37_lean lin3e137_cnt lin3e220_choice lin3e221_full lin3e222_pair lin3e223_token lin3e223_cycle lin3e223_place lin3e224_rear lin3e221_blocks lin3e308_gate lin3e308_test lin3e368_origin lin3e36_res lin3e36_resK lin3e92_inv lin3e83_law lin3e35_kap lin3e449_law lin3e450_trail lin3e502_date lin3e525_relay lin3e700_space lin3e703_open lin3e703_balance lin3e704_size lin3e704_hidden lin3e787_after lin3e787_site lin3e450_amount lin3e548_count lin3e699_bound lin3e92_crossz lin3e96_ind lin3e526_path lin3e224_class lin3e91_chain lin3e787_stop lin3e787_shift lin3e787_pair lin3f01_trail lin3f01_enter.
Local Open Scope nat_scope.
Local Transparent pairSite beforeShift.
Local Opaque trainRuns olderRuns trailIndex tailAt headFits.
Definition tailData n q rear mode (h a t:nat) (g:N) (R:list run) :=
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in
 let b:=20+8*q+8 in let u:=S (S (3+2*q)) in
 let O:=trailRuns (previousGaps ka q) rear in
 a=trailIndex ka h /\
 exists s m,carryData ka b u s m /\
 let w:=lowerGap ka j d (bigToken s m) in
 let cr:=cycleRear ka j d w in
 match mode with
 | CrossOne=>h=k /\ t=d /\ g=(bigToken s m-2)%N /\ R=O
 | CrossTwo=>h=S k /\ t=S d /\ g=N.of_nat (6*Lp (PK ka)) /\ R=trainRuns (PK ka) w O
 | CrossThree=>h=S (S k) /\ t=S d /\
    g=N.of_nat (countM ka (j+2) (S (2+d))+3) /\ R=olderRuns ka cr O
 | CrossFour=>h=S (S (S k)) /\ t=S (S d) /\ g=N.of_nat (6*Lp (PK ka)) /\
    R=trainRuns (PK ka) (produced ka j d) (olderRuns ka cr O)
 | MergeTwo=>h=S (S k) /\ t=S d /\
    g=N.of_nat (countM ka (j+2) (2+S d)+3) /\
    den R 0inf=frozenM ka (j+2) (S d) w (den O 0inf)
 | MergeFour=>False
 end.
Definition tailSite n q rear mode dst :=
 exists h a t g R,tailData n q rear mode h a t g R /\ (L6K (level n)<=g)%N /\
 tailAt n (Lres (S n) (Fb1R (S n))) h a t g R dst.
Definition tailGuard n q mode :=
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in
 match mode with
 | CrossOne=>headFits n k d
 | CrossTwo=>headFits n (S k) (S d)
 | CrossThree=>headFits n (S (S k)) (S d)
 | CrossFour=>headFits n (S (S (S k))) (S (S d))
 | MergeTwo=>(28*lin3e308_gate.amount ka (j+2) (S d)<2^pK ka)%Z
 | MergeFour=>False
 end.
Lemma turn_facts n q :
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in
 partialSpace n q ->
 3<=ka /\ j=20+8*(q+2) /\ largeExp ka j d /\ i0K ka+4<=firstIndex false k /\
 fitsK ka (pairBase ka false k+10) /\ 2*k+8<=cntA (S n) false.
Proof.
 intros ka k j d (L & Count & F). fold ka in L,F. fold k in Count,F.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (J:j=20+8*(q+2)) by (unfold j,firstIndex,origin,k;lia).
 split;[exact K|]. split;[exact J|]. split.
 { rewrite J. apply current_range. apply correct_date. apply correct_date in L. lia. }
 split.
 { apply correct_date in L. unfold firstIndex,origin,k,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 split;[exact F|]. unfold fourMore in Count. lia.
Qed.
Lemma index_facts ka k x :
 i0K ka+4<=firstIndex false k ->
 i0K ka+4<=firstIndex false (k+x) /\
 4<=trailIndex ka (k+x) /\
 firstIndex false (k+x)=i0K ka+trailIndex ka (k+x) /\
 i0K ka+(trailIndex ka (k+x)-2)+2=firstIndex false k+2*x /\
 trailIndex ka (k+x)=pairBase ka false k+2+2*x.
Proof.
 Local Transparent trailIndex.
 unfold trailIndex,pairBase,firstIndex,origin. lia.
 Local Opaque trailIndex.
Qed.
Theorem tail_one n q rear c :
 let ka:=level n in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) CrossOne ->
 tailGuard n q CrossOne -> beforeShift n q rear c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear CrossOne dst.
Proof.
 intros ka Room Test Guard (A & s & x & Bs & a0 & R0 & C & G & Ge & Gap & ->).
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 destruct Room as (L & _ & _).
 fold ka in K,J,E,I0,F,L,A,C,Gap |- *.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test.
 cbv beta iota zeta delta [tailGuard] in Guard. fold ka k d in Guard.
 pose proof (four_valid _ _ _ E) as V.
 destruct (index_facts ka k 0 I0) as (_ & A4 & X & Ei & Ea).
 replace (k+0) with k in A4,X,Ei,Ea by lia.
 set (a:=trailIndex ka k) in *. set (i:=i0K ka+(a-2)) in *.
 assert (Ej:i+2=j) by lia.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (g:=(bigToken s x-2)%N).
 set (l:=Lres (S n) (Fb1R (S n))).
 assert (Pay:(L6K ka<=g)%N).
 { exact (big_gap ka _ (proj1 (base_data _ _ _ _ _ K (ordinary_gates _ _ _ K A) C))). }
 assert (V1:valOKh ka i (d+1)).
 { replace (d+1) with (2+(d-1)) by (unfold d;lia). apply V. unfold d in *. lia. }
 assert (Cap:(capK ka<=tokJ ka i (d+1))%Z).
 { destruct A as (_ & _ & _ & (En & _)).
   replace (20+8*q+8+6) with i in En by lia.
   exact (proj2 (enable_down ka i _ (d+1) K En ltac:(unfold d;lia))). }
 pose proof (hidden_trail ka _ a d g O
    (restAt ka false (cntA (S n) false) k l) Bs a0 R0
    K F ltac:(lia) ltac:(unfold d;lia)) as Start.
 cbv zeta in Start. fold i in Start. specialize (Start V1 Cap G Ge Gap).
 assert (Ex:expOK i (2+d)).
 { unfold largeExp in E. unfold expOK. lia. }
 assert (Price:(2^pK ka<=1280*Yq ka i (2+d))%Z).
 { apply (cross_fail ka i d K);[rewrite Ej;apply V;lia|exact Ex|rewrite Ej;exact Test]. }
 assert (Ec:freeLeft n (Fb1R (S n)) q=
   ls (restAt ka false (cntA (S n) false) k l) (btoks (blocks ka i d))).
 { cbv beta iota zeta delta [freeLeft]. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) L).
   replace (20+8*q+8+6) with i by lia.
   replace (S (S (S (S (3+2*q))))) with d by (unfold d;lia). reflexivity. }
 rewrite Ec.
 destruct (finish_cross n l k a d g O _ A4 ltac:(unfold d;lia) X ltac:(lia) Ex Price Guard Pay Start)
   as (dst & Run & End).
 exists dst. split;[exact Run|].
 exists k,a,d,g,O. split;[|exact (conj Pay End)].
 split;[reflexivity|]. exists s,x. split;[exact C|]. cbv zeta.
 repeat split;reflexivity.
Qed.
Theorem tail_two n q rear c :
 let ka:=level n in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) CrossTwo ->
 tailGuard n q CrossTwo -> pairSite n q rear CrossTwo c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear CrossTwo dst.
Proof.
 intros ka Room Test Guard (A & s & m & C & Bound & After).
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,J,E,I0,F,A,C,Bound,After |- *.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test. destruct Test as (_ & Bad).
 cbv beta iota zeta delta [tailGuard] in Guard. fold ka k d in Guard.
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After.
 pose proof (four_valid _ _ _ E) as V.
 destruct (index_facts ka k 1 I0) as (I1 & A4 & X & Ei & Ea).
 replace (k+1) with (S k) in I1,A4,X,Ei,Ea by lia.
 set (a:=trailIndex ka (S k)) in *. set (i:=i0K ka+(a-2)) in *.
 assert (Ej:i=j) by lia.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (w:=lowerGap ka j d (bigToken s m)) in *.
 set (l:=Lres (S n) (Fb1R (S n))) in *.
 assert (V1:valOKh ka i (S d+1)).
 { rewrite Ej. replace (S d+1) with (2+d) by lia. apply V. lia. }
 destruct (placed_trail n (S k) (S d) w l O c (pairBase ka false k+10) I1 F
    ltac:(change (a<=pairBase ka false k+10);lia) ltac:(lia) V1 After) as (Pay & Start).
 fold ka a in Pay,Start.
 assert (Ex:expOK i (2+S d)) by (rewrite Ej;unfold largeExp in E;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+S d))%Z).
 { apply (cross_fail ka i (S d) K);[rewrite Ej;apply V;lia|exact Ex|rewrite Ej;exact Bad]. }
 destruct (finish_cross n l (S k) a (S d) _ _ c A4 ltac:(lia) X ltac:(lia) Ex Price Guard Pay Start)
   as (dst & Run & End).
 exists dst. split;[exact Run|].
 exists (S k),a,(S d). eexists. eexists. split;[|exact (conj Pay End)].
 split;[reflexivity|]. exists s,m. split;[exact C|]. cbv zeta.
 repeat split;reflexivity.
Qed.
Theorem tail_three n q rear c :
 let ka:=level n in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) CrossThree ->
 tailGuard n q CrossThree -> pairSite n q rear CrossThree c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear CrossThree dst.
Proof.
 intros ka Room Test Guard (A & s & m & C & Bound & After).
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,J,E,I0,F,A,C,Bound,After |- *.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test. destruct Test as (_ & _ & Bad).
 cbv beta iota zeta delta [tailGuard] in Guard. fold ka k d in Guard.
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After.
 destruct After as (_ & After).
 pose proof (four_valid _ _ _ E) as V.
 destruct (index_facts ka k 2 I0) as (I1 & A4 & X & Ei & Ea).
 replace (k+2) with (S (S k)) in I1,A4,X,Ei,Ea by lia.
 set (a:=trailIndex ka (S (S k))) in *. set (i:=i0K ka+(a-2)) in *.
 assert (Ej:i=j+2) by lia.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (w:=lowerGap ka j d (bigToken s m)) in *.
 set (l:=Lres (S n) (Fb1R (S n))) in *.
 rewrite <-older_runs in After.
 assert (V1:valOKh ka i (S d+1)).
 { rewrite Ej. replace (S d+1) with (2+d) by lia. apply V. lia. }
 destruct (returned_trail n (S (S k)) (S d) _ l _ c (pairBase ka false k+10) I1 F
    ltac:(change (a<=pairBase ka false k+10);lia) ltac:(lia) V1 After) as (Pay & Start).
 fold ka a in Pay,Start.
 assert (Ex:expOK i (2+S d)) by (rewrite Ej;unfold largeExp in E;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+S d))%Z).
 { apply (cross_fail ka i (S d) K);[|exact Ex|].
   - replace (i+2) with (j+4) by lia. apply V. lia.
   - replace (i+2) with (j+4) by lia. exact Bad. }
 destruct (finish_cross n l (S (S k)) a (S d) _ _ c A4 ltac:(lia) X ltac:(lia) Ex Price Guard Pay Start)
   as (dst & Run & End).
 exists dst. split;[exact Run|].
 exists (S (S k)),a,(S d). eexists. eexists. split;[|exact (conj Pay End)].
 split;[reflexivity|]. exists s,m. split;[exact C|]. cbv zeta.
 repeat split;reflexivity.
Qed.
Theorem tail_four n q rear c :
 let ka:=level n in
 partialSpace n q -> 2*(18+4*q)+12<=cntA (S n) false ->
 stopSpec ka (20+8*(q+2)) (3+2*(q+2)) CrossFour ->
 tailGuard n q CrossFour -> pairSite n q rear CrossFour c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear CrossFour dst.
Proof.
 intros ka Room Room2 Test Guard (A & s & m & C & Bound & After).
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,J,E,I0,F,A,C,Bound,After |- *.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test.
 destruct Test as (_ & _ & _ & Bad).
 cbv beta iota zeta delta [tailGuard] in Guard. fold ka k d in Guard.
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After.
 destruct After as (_ & After).
 pose proof (four_valid _ _ _ E) as V.
 destruct (index_facts ka k 3 I0) as (I1 & A4 & X & Ei & Ea).
 replace (k+3) with (S (S (S k))) in I1,A4,X,Ei,Ea by lia.
 set (a:=trailIndex ka (S (S (S k)))) in *. set (i:=i0K ka+(a-2)) in *.
 assert (Ej:i=j+4) by lia.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (w:=lowerGap ka j d (bigToken s m)) in *.
 set (l:=Lres (S n) (Fb1R (S n))) in *.
 rewrite <-older_runs in After.
 assert (V1:valOKh ka i (S (S d)+1)).
 { rewrite Ej. replace (S (S d)+1) with (2+S d) by lia. apply V. lia. }
 destruct (placed_trail n (S (S (S k))) (S (S d)) _ l _ c (pairBase ka false k+10) I1 F
    ltac:(change (a<=pairBase ka false k+10);lia) ltac:(lia) V1 After) as (Pay & Start).
 fold ka a in Pay,Start.
 assert (Ex:expOK i (2+S (S d))) by (rewrite Ej;unfold largeExp in E;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+S (S d)))%Z).
 { apply (cross_fail ka i (S (S d)) K);[|exact Ex|].
   - replace (i+2) with (j+6) by lia. apply V. lia.
   - replace (i+2) with (j+6) by lia. exact Bad. }
 destruct (finish_cross n l (S (S (S k))) a (S (S d)) _ _ c A4 ltac:(lia) X ltac:(lia) Ex Price Guard Pay Start)
   as (dst & Run & End).
 exists dst. split;[exact Run|].
 exists (S (S (S k))),a,(S (S d)). eexists. eexists. split;[|exact (conj Pay End)].
 split;[reflexivity|]. exists s,m. split;[exact C|]. cbv zeta.
 repeat split;reflexivity.
Qed.
Theorem tail_merge n q rear c :
 let ka:=level n in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) MergeTwo ->
 tailGuard n q MergeTwo -> pairSite n q rear MergeTwo c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear MergeTwo dst.
Proof.
 intros ka Room Test Guard (A & s & m & C & Bound & After).
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,J,E,I0,F,A,C,Bound,After |- *.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test.
 destruct Test as (_ & Two & NoPay).
 cbv beta iota zeta delta [tailGuard] in Guard. fold ka k d j in Guard.
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After.
 destruct After as (Data & ->).
 pose proof (four_valid _ _ _ E) as V.
 destruct (index_facts ka k 2 I0) as (I1 & A4 & X & Ei & Ea).
 replace (k+2) with (S (S k)) in I1,A4,X,Ei,Ea by lia.
 set (a:=trailIndex ka (S (S k))) in *.
 assert (Ej:j+2=i0K ka+(a-2)) by lia.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (w:=lowerGap ka j d (bigToken s m)) in *.
 set (l:=Lres (S n) (Fb1R (S n))) in *.
 assert (V2:valOKh ka (j+2) (2+S d)) by (apply V;lia).
 assert (Ex:expOK (j+2) (2+S d)) by (exact (valOKh_exp ka K _ _ V2)).
 assert (Wide:wide_band ka (j+2) (2+S d)).
 { apply (wide_Y ka (j+2) (2+S d) K ltac:(lia) Ex). exact Guard. }
 destruct (wide_truncated ka (pairBase ka false k+10) a (j+2) (S d) w
    (restAt ka false (cntA (S n) false) (S (S k)) l) O K F ltac:(lia) Ej ltac:(lia)
    V2 Two Wide Data Bound) as (Pay & _ & Rt & H & Path & Start).
 assert (P160:(2^pK ka<=160*Yq ka (j+2) (2+S d))%Z).
 { pose proof (proj2 (merge_amount ka (j+2) (S d) K V2)) as M.
   unfold lin3e308_gate.amount in M.
   destruct (Z_lt_le_dec (160*Yq ka (j+2) (2+S d)) (2^pK ka)) as [L|L];[exfalso;exact (NoPay (M L))|exact L]. }
 rewrite Ej in Ex,P160.
 pose proof (head_slack n (S (S k)) a (S d) A4 ltac:(lia) X ltac:(lia) Ex P160) as Fits.
 assert (Price:(2^pK ka<=1280*Yq ka (i0K ka+(a-2)) (2+S d))%Z).
 { pose proof (Z.pow_pos_nonneg 2 (pK ka) ltac:(lia) ltac:(unfold pK;lia)). lia. }
 destruct (finish_cross n l (S (S k)) a (S d) _ Rt _ A4 ltac:(lia) X ltac:(lia) Ex Price Fits Pay Start)
   as (dst & Run & End).
 exists dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Path) Run)|].
 exists (S (S k)),a,(S d). eexists. exists Rt. split;[|exact (conj Pay End)].
 split;[reflexivity|]. exists s,m. split;[exact C|]. cbv zeta.
 repeat split;try reflexivity. symmetry. exact H.
Qed.
Theorem selected_tail n q rear mode c :
 let ka:=level n in
 partialSpace n q -> 2*(18+4*q)+12<=cntA (S n) false ->
 stopSpec ka (20+8*(q+2)) (3+2*(q+2)) mode -> tailGuard n q mode ->
 selected n q rear mode c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear mode dst.
Proof.
 intros ka Room Room2 Test Guard Site. destruct mode;cbn [selected] in Site.
 - exact (tail_one n q rear c Room Test Guard Site).
 - exact (tail_two n q rear c Room Test Guard Site).
 - exact (tail_merge n q rear c Room Test Guard Site).
 - exact (tail_three n q rear c Room Test Guard Site).
 - exact (tail_four n q rear c Room Room2 Test Guard Site).
 - destruct Guard.
Qed.
Lemma last_room n :
 let k:=level n in 7<=k -> 2*(18+4*lastTurn k)+12<=cntA (S n) false.
Proof.
 intros k K. destruct (turn_spec k K) as (L & _ & B).
 pose proof (charge_late k _ (B (lastTurn k-1) ltac:(lia))) as U.
 pose proof (stack_size n) as A. fold k in A.
 pose proof (psize k ltac:(lia)) as P. unfold pK in *. lia.
Qed.
Theorem site_tail n U c :
 let k:=level n in let q:=lastTurn k in let mode:=chooseStop k q in
 7<=k -> tailGuard n q mode -> siteAt n U c ->
 exists dst,c -[tm]->* dst /\ tailSite n q (lastRear k U) mode dst.
Proof.
 intros k q mode K Guard (_ & _ & Test & Site).
 exact (selected_tail n q _ mode c (room_to_cross n K) (last_room n K) Test Guard Site).
Qed.
