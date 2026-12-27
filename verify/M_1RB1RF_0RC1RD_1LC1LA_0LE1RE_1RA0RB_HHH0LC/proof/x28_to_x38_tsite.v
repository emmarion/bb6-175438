(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret e105_to_e107_skel e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e20_to_ex5_tie
 e213_to_e220_choice e213_to_e221_partial e227_to_e335_child e227_to_e610_mature e252_to_e391_range e308_factor_to_test e33_to_e115_p10 e36_to_e78_old
 e448_to_f23_slots e477_to_f03_head e499_to_e512_hit e610_to_h07_all e74_to_e196_spill e775_to_xu2_fall e83_to_e89_tokj e84_to_zq_form
 e89_to_e701_range f14_to_v04_gain f15_to_w59_price h92_to_x75_band h94_to_x28_fser.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3x28_fsite.
Import lin3r_rules lin3r_round lin3b2_rle lin3e13_turn lin3e20_asc lin3e93_sweep lin3h05_origin lin3h07_shift lin3e787_stop lin3e787_first
 lin3e787_after lin3e221_loop lin3e223_place lin3e223_token lin3e227_relay lin3h94_tail lin3f01_enter lin3e137_cnt lin3e35_kap lin3e83_law lin3e36_res
 lin3e36_resK lin3e96_ind lin3e368_origin lin3e37_lean lin3f01_tight lin3e220_choice.
Local Opaque lin3e525_bridge.freeAt upperP freeAtO.
Definition fullBandO n o Q :=
 let ka:=level n in let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 (15*lin3e701_range.deficit ka (j+2) (2+S d)<=352*4^Z.of_nat (PK ka))%Z.
Definition fullPrice ka (g cr:N) :=
 let p:=2*PK ka+3 in
 lin3e105_skel.rN g=3 /\ (Z.of_N g<=64*p4 (upperP ka))%Z /\ lin3e51_wakef.bchk p cr=true /\
 (p4 (upperP ka)<=Z.of_N (cr-lin3e51_wakef.bneed p)<=64*p4 (upperP ka))%Z /\
 lin3e105_skel.rN (cr-lin3e51_wakef.bneed p)=3.
Theorem tail_fullO o n Fb Q (Rr:list run) c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let a:=trailIndexO ka o h in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA (S n) o -> 2*k+12<=cntA (S n) o ->
 fitsK ka (pairBase ka o k+10) ->
 stopSpec ka j d MergeTwo -> fullBandO n o Q ->
 lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists g cr Rt dst,c -[tm]->+ dst /\
  (L6K ka<=g)%N /\ den Rt 0inf=lin3e136_foldv.itemV (lin3e731_render.Bword (PK ka) cr) (den Rr 0inf) /\
  tailAtO o n (Lres (S n) Fb) h a (S d) g Rt dst /\ fullPrice ka g cr.
Proof.
 intros ka k j d h a L Count Room2 F Test Band (A & s & x & Bs & a0 & R0 & C & G & Ge & Gap & ->).
 fold ka in A,C.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & Ni & Nt).
 pose proof (index_line o Q) as Id.
 assert (H0:i0K ka+4<=firstIndex o k).
 { pose proof L as L'. apply correct_dateO in L'. unfold firstIndex,k,pairsO,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 rewrite Nk in Count. fold k in Count.
 pose proof Test as (One & Two & NoPay).
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (a0-2)) _) in Gap.
 assert (Ej:nextEight (indexO o Q+8)=firstIndex o k).
 { unfold relayIndex in Id. unfold nextEight,k. lia. }
 destruct (place_first n o k _ (indexO o Q+8) (S (S (countO o Q))) (Lres (S n) Fb) (den R0 0inf)
    s x (repeat Tp (S (N.to_nat (a0-2)))) Bs _
    H0 ltac:(unfold nextEight in Ej;lia) Count F (le_n _) A One C eq_refl G Gap) as (Bound & mid & Move & Placed).
 fold ka j d in Bound,Placed,Move.
 set (w:=lowerGap ka j d (bigToken s x)) in *.
 destruct (run_after_first n o k _ d w (Lres (S n) Fb) (den Rr 0inf) mid MergeTwo ltac:(fold ka;lia) Count F (le_n _)
   ltac:(fold ka;rewrite <-Ej;exact Test) ltac:(fold ka;rewrite <-Ej;exact One) Bound Placed) as (mid2 & Move2 & After).
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After. rewrite <-Ej in After. fold j w in After.
 destruct After as (Data & ->).
 destruct (lin3x28_fser.series_fullO o n Q (L6K ka) L Room2 Two NoPay (N.le_refl _))
  as (_ & (A4 & X & Ex & P2) & V2).
 cbv zeta in A4,X,Ex,P2,V2. fold ka k j d in A4,X,Ex,P2,V2. fold h in A4,X,Ex,P2. fold a in A4,X,Ex,P2.
 assert (Facts:i0K ka+(a-2)=j+2 /\ a<=pairBase ka o k+10).
 { pose proof L as L'. apply correct_dateO in L'. unfold a,trailIndexO,pairBase,h,firstIndex,k,pairsO,j,nextEight,indexO,i0K in *.
   pose proof (Nat.Div0.mul_div_le ka 2). clear - A4 Ej H H0 K L' Og X j ka;lia. }
 destruct Facts as (Ei & Ea).
 destruct (lin3v02_merge.full_truncated ka (pairBase ka o k+10) a (j+2) (S d) w
   (restAt ka o (cntA (S n) o) (S (S k)) (Lres (S n) Fb)) Rr K F ltac:(clear - A4 Ea a k ka;lia) ltac:(clear - A4 Ei a j ka;lia) ltac:(clear - d;lia)
   V2 Two (lin3v04_base.base_merge ka (j+2) (S d) K V2 Data Band) Data Bound) as (Pay & _ & Rt & H & Path & Start).
 assert (N:2*h+4<=cntA (S n) o) by (unfold h;lia).
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;(clear - ka;lia)).
 assert (Price:(2^pK ka<=1280*Yq ka (i0K ka+(a-2)) (2+S d))%Z) by (clear - A4 P2 Pos a d ka;lia).
 assert (Fits:headFitsO o n h (S d)).
 { unfold headFitsO. fold ka.
   set (m:=S n) in *. set (u:=turnsLeftO o m h) in *.
   assert (M:m+3=ka) by (unfold m,ka,level;lia).
   destruct (turns_specO o m h N) as (U & Lc). fold u in U,Lc.
   set (i:=i0K ka+(a-2)) in *.
   assert (Z0:cntA m o+origin o=i0K ka+a+2*u+leftCountO o m) by (unfold firstIndex in X;(clear - A4 Lc X a h ka m u;lia)).
   pose proof (align_lastO o m i u ltac:(unfold i;(clear - A4 Z0 a ka m u;lia))) as Al. rewrite M in Al.
   destruct (seed_casesO o m) as (B & D). rewrite M in D.
   destruct u as [|v];[(clear - U d ka m;lia)|]. replace (S v-1) with v by (clear - A4 a;lia).
   apply slack_room. unfold firstCount.
   exact (lin3e705_price.count_room ka i (S d) _ _ v B D ltac:(clear - d;lia) Ex Al P2). }
 destruct (finish_crossO o n (Lres (S n) Fb) h a (S d) _ Rt _ A4 ltac:(lia) X N Ex Price Fits Pay Start)
   as (dst & Run & End).
 destruct (lin3f16_price.carried_token ka _ _ s x K A C) as ((T1 & T2) & T3).
 destruct (lin3v08_bill.full_price ka j d (bigToken s x) K (conj T1 T2) T3 One Two V2 Band) as (Bc & Cr & Res).
 destruct (lin3v04_gain.gain_res ka (j+2) (S d) K V2 (proj2 Two)) as (G3 & _ & GU).
 exists (N.of_nat (countM ka (j+2) (2+S d)+3)),(N.of_nat (residueM ka (j+2) (2+S d) w)),Rt,dst.
 split.
 { refine (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ _ Move2) Path) Run).
   unfold Walk,freeLeftO. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) L).
   unfold lin3w_wipe.CHr in Move.
   pose proof (lin3r_round.rs_repP (S (N.to_nat (a0-2))) [] (den R0 0inf)) as U.
   rewrite app_nil_r in U. rewrite U in Move.
   replace (N.to_nat a0) with (S (S (N.to_nat (a0-2)))) by (clear - A4 Ge a;lia).
   replace (S (S (S (S (countO o Q))))) with (twoExtra (S (S (countO o Q)))) by (unfold twoExtra;(clear;lia)).
   exact Move. }
 split;[exact Pay|]. split.
 { rewrite <-H. rewrite <-lin3f15_child.older_item,lin3f01_enter.older_runs. reflexivity. }
 split;[exact End|].
 exact (conj G3 (conj (GU Band) (conj Bc (conj Cr Res)))).
Qed.
End lin3x28_fsite.

Module lin3x38_tsite.
Import lin3r_rules lin3r_round lin3b2_rle lin3e13_turn lin3e20_asc lin3h05_origin lin3h07_shift lin3e221_place lin3e787_stop lin3e787_first
 lin3e787_after lin3e221_loop lin3e223_place lin3e223_token lin3e227_relay lin3h94_tail lin3f01_enter lin3e108_l1s lin3e137_cnt lin3e326_tokens
 lin3e35_kap lin3e83_law lin3e224_class lin3e308_test lin3e92_inv lin3e36_res lin3e36_resK lin3e96_ind lin3e368_origin lin3e326_convert lin3e37_lean
 lin3e220_choice.
Local Opaque lin3e525_bridge.freeAt upperP freeAtO.
Theorem returned_trailO o n h t m l Rr c nn :
 let ka:=level n in let a:=trailIndexO ka o h in let i:=i0K ka+(a-2) in
 i0K ka+4<=firstIndex o h -> fitsK ka nn -> a<=nn -> 1<=t -> valOKh ka i (t+1) ->
 lin3e368_origin.slot n o h t (Returned m) l (den Rr 0inf) c ->
 (L6K ka<=N.of_nat (m+3))%N /\
 lin3e108_l1s.TrL ka a t (N.of_nat (m+3)) [] Rr (restAt ka o (cntA (S n) o) h l) c.
Proof.
 intros ka a i I F A T V (_ & _ & (Floor & M & ->)).
 fold ka. assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (slot_indexO ka o h I) as (A4 & _ & E & _). fold a in A4,E. fold i in E.
 split;[exact (lin3e326_convert.ample_trail _ _ K M)|].
 unfold walking. rewrite E.
 replace (N.of_nat (5+m)) with (N.of_nat (m+3)+2)%N by lia.
 apply (truncated_walk ka nn a t _ _ _ K F (conj A4 A) T V).
 fold i. rewrite <-E. apply (proj2 Floor). lia.
Qed.
End lin3x38_tsite.
