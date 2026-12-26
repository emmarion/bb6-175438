From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b1_jump lin3b2_rle lin3c3_marker lin3e107_cfold lin3e13_turn lin3e190_merge lin3e194_cut lin3e197_span lin3e20_asc lin3e20_zone lin3e213_contact lin3e213_train lin3e221_loop lin3e223_place lin3e224_rear lin3e227_relay lin3e230_cost lin3e233_mark lin3e233_middle lin3e233_pass lin3e233_train lin3e233_word lin3e234_fall lin3e247_paid lin3e247_value lin3e249_fall lin3e249_guard lin3e249_room lin3e257_budget lin3e257_gate lin3e258_forecast lin3e25_body lin3e276_enter lin3e276_trail lin3e277_rows lin3e279_rows lin3e280_gap lin3e281_clear lin3e41_tow lin3e529_install lin3e52_even lin3e582_path lin3e82_tok lin3e93_sweep lin3e9_inv lin3e9_ret lin3h05_origin lin3h07_all lin3h07_young lin3h08_back lin3h08_path lin3h09_down lin3h09_side lin3h10_exit lin3m2_ahalf lin3r_round lin3r_rules lin3s3_ret lin3t_round.
From L3 Require Import lin3e233_word lin3e107_cfold lin3e194_cut lin3e190_merge lin3e82_tok lin3m2_ahalf.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_gate.
From Coq Require Import Bool.
From L3 Require Import lin3b1_jump lin3s3_ret lin3e9_inv lin3e257_budget lin3e258_forecast lin3e276_trail lin3e276_enter lin3e277_rows lin3e280_gap lin3e20_asc lin3e230_cost.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3e41_tow lin3e224_rear lin3e582_path lin3e227_relay lin3e529_install lin3e281_clear lin3e20_zone lin3e279_rows lin3e9_ret lin3e197_span lin3b2_rle lin3c3_marker lin3r_round lin3t_round lin3e233_middle lin3e13_turn lin3e234_fall lin3e25_body lin3h05_origin lin3h07_young lin3h07_all lin3h08_back lin3h08_path lin3e233_pass lin3e233_train lin3e233_mark lin3e213_train lin3h09_down lin3h09_side lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3h10_exit lin3e247_paid lin3e247_value lin3e249_guard lin3e249_room lin3e249_fall lin3e52_even lin3e213_contact.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Definition hit_any q p b v dst l Bs s m G :=
 let I:=atOdd q s G in let f:=3+z3 q p in
 let F:=FO q t1 in let U:=offset F s (N.to_nat G) in let j:=stopAt F U in let h:=remGap F U in
 let B:=mass F s (N.to_nat m) (N.to_nat G) in
 lin3e233_middle.middle q I /\
 exists a X amount,
 Rep (lin3e233_word.firstOdd q I) X (N.of_nat h) /\
 amount=(B-(cellsFN F j+h))+clS (lin3e233_word.firstOdd q I) X+h+olen1 (lastObj p (paidG p))+(b-paidG p) /\
 Z.of_N a=token5 f v (debt5 q p I b) amount /\
 (2<=a)%N /\
 dst=overflow3 l Bs (final5 (v+f)) a 0 0inf.
Local Transparent after_any.
Theorem hit_tail q p b v c l Bs s m G :
 scales3 q p -> scales5 (3+z3 q p) v -> (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 after_any q p (paidG p) ([S0]^^(b-paidG p) *> fzV (S v) 0inf) c (ls l (btoks Bs)) s m G ->
 exists dst, c -[tm]->+ dst /\ hit_any q p b v dst l Bs s m G.
Proof.
 intros A K T (M & _ & W & Z & u & X & RX & R & -> & Balance).
 destruct (contact5 q p _ b W Z u (ls l (btoks Bs)) (fzV (S v) 0inf) A M T R) as (Ready & Step).
 assert (Band:within5 (size5 q p) (value (size5 q p) (debt5 q p (atOdd q s G) b))).
 { unfold value,debt5. rewrite Z.sub_add. exact (signal_band q p _ b A M (proj2 T)). }
 destruct (overflowV _ _ _ _ (ls l (btoks Bs)) K Band Ready) as (a' & Ge & Eq & End).
 eexists. split;[exact (evstep_progress_trans _ _ _ _ Step End)|].
 split;[exact M|].
 exists a',X,(full KE [] W u (N.to_nat Z+(b-paidG p))).
 split;[exact RX|]. split.
 - unfold full. rewrite Nat.add_assoc. exact (f_equal (fun x=>x+(b-paidG p)) Balance).
 - split;[exact Eq|]. split;[exact Ge|]. reflexivity.
Qed.
Local Opaque after_any.
Fixpoint hitten_any ds ss r s n l p b v0 dst {struct ds} : Prop :=
 match ds,ss with
 | d::tail,(rs,G,Some g,Some gf)::t=>
    let P:=dP d in let x:=outR d r (length rs) in
    let v:fields:=(length rs,G,Some g,Some gf) in
    exists Bs u m,
    left_labels P rs r s n Bs /\ ge2 Bs /\ measured_child P x g u m /\
    match tail with
    | []=>t=[] /\ hit_any (S (Pnx P)) p b v0 dst l Bs u m (Z.to_N (thirdGap P gf))
    | _::_=>hitten_any tail t (forecast d r v) u m (ls l (btoks Bs)) p b v0 dst
    end
 | _,_=>False
 end.
Local Opaque after_any hit_any lin3e246_phase.stoppedOdd left_labels measured_child thirdGap.
Lemma rows_hit_any ds ss r s n l p b v c :
 scales3 (child_size ds) p -> scales5 (3+z3 (child_size ds) p) v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size ds) p))%Z ->
 crossed_any ds ss r s n l p (paidG p) ([S0]^^(b-paidG p) *> fzV (S v) 0inf) c ->
 exists dst, c -[tm]->+ dst /\ hitten_any ds ss r s n l p b v dst.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l H K B T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] u];try contradiction.
 destruct T as (Bs & a & m & X & Y & Z0 & T).
 destruct t as [|e t].
 - destruct T as (-> & T).
   destruct (hit_tail (S (Pnx (dP d))) p b v c _ _ _ _ _ H K B T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 (conj eq_refl Sent)))).
 - destruct (IH u _ _ _ _ H K B T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 Sent))).
Qed.
Theorem rows_tail_any ds ss r s n l Rt p b v c :
 scales3 (child_size ds) p -> scales5 (3+z3 (child_size ds) p) v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size ds) p))%Z ->
 mk6 *> lin3e197_span.behind (S (S p)) b (fzV (S v) 0inf)=den Rt 0inf ->
 stopped_rows ds ss r s n l Rt c ->
 exists dst, c -[tm]->+ dst /\ hitten_any ds ss r s n l p b v dst.
Proof.
 intros A K Band E T.
 pose proof (paidG_eq p) as U. pose proof (four_pos p) as P4.
 assert (Paid:paidG p<=b) by (clear - U P4 Band;lia).
 assert (E':mk6 *> lin3e197_span.behind (S (S p)) (paidG p) ([S0]^^(b-paidG p) *> fzV (S v) 0inf)=den Rt 0inf).
 { rewrite <-E. unfold lin3e197_span.behind. rewrite <-zsplit.
   replace (paidG p+(b-paidG p)) with b by lia. reflexivity. }
 destruct (rows_any ds ss r s n l Rt p (paidG p) _ c A (Z.eq_le_incl _ _ (eq_sym U)) E' T)
   as (mid & Run & Rows).
 destruct (rows_hit_any ds ss r s n l p b v mid A K Band Rows) as (dst & Path & Sent).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run Path)|exact Sent].
Qed.
Local Transparent hit_any.
Theorem restore_hit ds ss r s n l p b v0 dst :
 hitten_any ds ss r s n l p b v0 dst ->
 exists a Bs, (2<=a)%N /\ ge2 Bs /\
 dst=overflow3 l Bs (final5 (v0+(3+z3 (child_size ds) p))) a 0 0inf /\
 forall v R P, gapsR Bs ([S0]^^v *> den R 0inf)=
 [S0]^^(N.to_nat (bigToken s n-2)) *>
 denZ P (zoneT ds (cleared ds ss r (N.of_nat (v+2))) []) R.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & a & m & X & Y & M & T).
 destruct t as [|f t].
 - destruct T as (-> & Mid & a0 & X0 & amount & RepX & Am & Ya & Ge & ->).
   exists a0,Bs. refine (conj Ge (conj Y (conj eq_refl _))).
   intros v R P. unfold denZ. rewrite cleared_runs.
   replace v with (N.to_nat (N.of_nat (v+2)-2)) at 1 by lia.
   exact (restore_row _ _ _ _ _ _ _ _ X).
 - set (row:=(rs,G,Some g,Some gf)) in *.
   set (r':=forecast d r (brief row)).
   destruct (IH z r' a m (ls l (btoks Bs)) T) as (a0 & Us & Low & Ge & Run & A).
   exists a0,(Us++Bs). split;[exact Low|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split.
   + unfold overflow3 in *. rewrite btoks_app,ls_app3. exact Run.
   + intros v R P. rewrite lin3e9_ret.gapsR_app,(A v R P).
     unfold denZ. rewrite !cleared_runs,(child_coin d r rs G g gf a m M).
     exact (restore_row _ _ _ _ _ _ (coin d r row) (rebuild (f::t) z r' (N.of_nat (v+2)) R) X).
Qed.
Local Opaque hit_any.
Lemma fin_blank : Fin 0inf.
Proof. exact (Fin_den []). Qed.
Theorem exit_fail_plan n Fb R Q d ds row t c p b v :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size (d::ds)) p))%Z ->
 mk6 *> lin3e197_span.behind (S (S p)) b (fzV (S v) 0inf)=den R 0inf ->
 shortPath d ds row t rr ->
 freeAtT n Fb R Q (zoneT (d::ds) (row::t) []) c ->
 exists dst u x, c -[tm]->+ dst /\ carryData ka (17+8*Q+8) (S (S (2+2*Q))) u x /\
 hitten_any (d::ds) (row::t) rr u x (freeLeftT n Fb Q) p b v dst.
Proof.
 intros ka rr f E Size K Band Tail H F.
 destruct (path_stopT n Fb R Q d ds row t c E H F) as (mid & Path & u & x & C & Stop).
 destruct (rows_tail_any _ _ _ _ _ _ R p b v mid Size K Band Tail Stop) as (dst & Run & Fall).
 exists dst,u,x. exact (conj (progress_trans _ _ _ _ Path Run) (conj C Fall)).
Qed.
Theorem return_hit n Fb Q ds ss rr u x p b v c :
 let ka:=level n in let f':=final5 (v+(3+z3 (child_size ds) p)) in
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 carryData ka (17+8*Q+8) (S (S (2+2*Q))) u x ->
 hitten_any ds ss rr u x (freeLeftT n Fb Q) p b v c ->
 exists a R dst, (2<=a)%N /\
 lin3m2_ahalf.WOv f' *> [S0]^^0 *> 0inf=den R 0inf /\ c -[tm]->+ dst /\
 freeAtT n Fb R (S Q) (zoneT ds (cleared ds ss rr a) []) dst.
Proof.
 intros ka f' Young Room Carry Fall.
 destruct (restore_hit _ _ _ _ _ _ _ _ _ _ Fall) as (a & Bs & Low & Ge & -> & Gap).
 fold f' in Gap |- *.
 assert (Z1:Fin (lin3m2_ahalf.WOv f' *> [S0]^^0 *> 0inf)).
 { apply Fin_app. apply Fin_pow. exact fin_blank. }
 destruct Z1 as (R & U).
 exists a,R.
 specialize (Gap (N.to_nat a-2) R (upperP ka)). rewrite <-U in Gap.
 rewrite <-(lin3e13_turn.rs_tl0_rep (N.to_nat a-2) (lin3m2_ahalf.WOv f' *> [S0]^^0 *> 0inf)) in Gap.
 replace (N.of_nat (N.to_nat a-2+2)) with a in Gap by lia.
 destruct (shift_roomO true n Fb Q u x Bs (repeat Tp (S (N.to_nat a-2))) (lin3m2_ahalf.WOv f' *> [S0]^^0 *> 0inf) R _
    Young Room Carry Ge eq_refl Gap) as (last & Move & A).
 exists last. rewrite over_frozen by exact Low. rewrite left_true,free_true in *.
 exact (conj Low (conj U (conj Move A))).
Qed.
Theorem exit_fail_any n Fb Q d ds row t c p b v :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size (d::ds)) p))%Z ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 shortPath d ds row t rr ->
 irrFar n Fb true (S (S p)) b (fzV (S v) 0inf) Q (zoneT (d::ds) (row::t) []) c ->
 exists a dst, (2<=a)%N /\ c -[tm]->+ dst /\
 irrFar n Fb false (final5 (v+f)) 0 0inf (S Q) (zoneT (d::ds) (cleared (d::ds) (row::t) rr a) []) dst.
Proof.
 intros ka rr f E Size K Band Young Room H (F & R & Far & Free).
 destruct (exit_fail_plan n Fb R Q d ds row t c p b v E Size K Band Far H Free)
   as (mid & u & x & Path & Carry & Fall).
 destruct (return_hit n Fb Q _ _ _ u x p b v mid Young Room Carry Fall)
   as (a & R' & dst & Low & Keep & Move & A).
 exists a,dst.
 refine (conj Low (conj (progress_trans _ _ _ _ Path Move) (conj fin_blank _))).
 exists R'. exact (conj Keep A).
Qed.
