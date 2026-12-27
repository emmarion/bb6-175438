(* 42 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym d0_to_e12_ret d31_to_e16_pi d40_to_r20_jumpc e126_to_e402_gate e17_to_f74_low e184_to_e227_upper
 e208_to_e371_end e213_to_e220_choice e222_to_e364_carry e224_to_e483_uniform e227_to_e335_child e227_to_e610_mature e229_to_e549_four
 e232_to_e493_land e239_to_e506_start e267_to_e581_range e26_to_e485_digits e272_to_e501_sheet e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall
 e30_to_e40_chk e354_to_e490_anchor e36_to_e78_old e38_to_e579_speed e38_to_e772_index e481_to_e597_fixed e482_to_e492_test e492_to_e500_up
 e493_to_e497_balance e494_to_e499_train e495_class_to_class e495_to_e498_late e496_extra_to_relay e500_place_to_relay e503_to_e538_tests
 e505_to_e537_single e506_cycle_to_wipe e74_to_e196_spill e83_to_e89_tokj e89_to_e701_range e92_to_e509_factor m1_to_m2_reent.
From L3 Require lin3e504_age lin3e505_raw.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e499_align.
Import lin3e92_inv lin3e227_relay lin3e228_capacity lin3e38_k2 lin3e27_geo lin3e497_norm.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem row_value ka i t :
 6<=ka -> expOK i (2+t) ->
 balanceAt ka (i+8) (S (S t))=(lam2*balanceAt ka i t+kap2K ka)%Z.
Proof.
 intros K E. unfold balanceAt. rewrite (shift_direct ka i t ltac:(lia) E). apply affine_next.
Qed.
Local Opaque lin3e224_class.balanced remT vL.
End lin3e499_align.

Module lin3e500_amount.
Import Individual62 lin3e92_inv lin3e223_token lin3e223_place lin3e223_cycle lin3e224_rear lin3e497_balance lin3e224_balance lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition saved_amount ka i t :=
 let x:=remT ka i (2+t) in
 Z.to_N (6+(outputPsi ka x+5*outputMass ka x)/15).
Theorem saved_exact ka i t s m :
 (6<=ka)%nat -> (2*(2+t)+5<=i /\ i+6<=12*ka)%nat -> carryData ka i t s m ->
 bigToken s m=saved_amount ka i t.
Proof.
 intros H I C. destruct (direct_data ka i t s m H I C) as (_ & E & _).
 unfold saved_amount. cbv zeta. rewrite <-E.
 replace (6+15*(Z.of_N (bigToken s m)-6)/15) with (Z.of_N (bigToken s m)) by lia.
 symmetry. apply N2Z.id.
Qed.
Local Open Scope nat_scope.
Definition saved_gap ka i t :=
 cycleRear ka (i+8) (S (S t)) (lowerGap ka (i+8) (S (S t)) (saved_amount ka i t)).
Local Open Scope Z_scope.
Definition amount_ok ka i t :=
 let X:=Z.of_N (saved_amount ka i t) in let x:=remT ka i (2+t) in
 3*p4 (upperP ka)<=X /\ 15*(X-6)=outputPsi ka x+5*outputMass ka x.
Theorem amount_from_child ka i t s m :
 (6<=ka)%nat -> (2*(2+t)+5<=i /\ i+6<=12*ka)%nat ->
 carryData ka i t s m -> amount_ok ka i t.
Proof.
 intros K I C. unfold amount_ok. rewrite <-(saved_exact ka i t s m K I C).
 destruct (direct_data _ _ _ _ _ K I C) as (L & U & _). exact (conj L U).
Qed.
End lin3e500_amount.

Module lin3e500_join.
Import Individual62 lin3r_rules lin3e35_kap lin3e137_cnt lin3e359_return lin3e359_end lin3e360_open lin3e366_join lin3e371_drain lin3e221_loop
 lin3e486_front lin3e220_merge lin3e222_guard lin3e222_child lin3e223_place lin3e203_ret lin3e494_front lin3e222_pair lin3e38_cyc lin3e227_above
 lin3e499_train lin3e496_relay lin3e500_relay lin3e500_amount lin3e500_price lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition saved_budget ka j h d :=
 let z:=depthD ka in let e:=throughD ka z in
 (p4 (S e)<=Z.of_nat j<=16*p4 e /\
 d-power (next_size (P0K ka))-power z-power e<=Z.of_nat h)%Z.
Definition saved_input n Fb R i t j h :=
 let ka:=level n in let e:=throughD ka (depthD ka) in
 underToken (from_index (S n) Fb (i+8)) (stripe ka (i+6) (S (S t)))
    (saved_amount ka i t) j (trainE e h R).
Theorem from_return n Fb R d src :
 6<=level n -> returned28 n Fb R d src ->
 let ka:=level n in
 amount_ok ka 20 3 /\
 exists j h, saved_budget ka j h d /\ src -[tm]->+ saved_input n Fb R 20 3 j h.
Proof.
 intros K (f & W & s & x & u & v & j & h & (Far & _) & _ & C & Small & B & (J & H & V & _) & Path) ka.
 fold ka in K,C,Far,J,H,V,Small,B,Path.
 split;[exact (amount_from_child ka 20 3 u v K ltac:(lia) C)|].
 exists j,h. split.
 - unfold saved_budget. cbv zeta. split;[split;[exact J|]|clear - H Far;lia].
   rewrite V. exact (train_price _ _ _ _ _ K Small B).
 - unfold saved_input. rewrite (saved_exact ka 20 3 u v K ltac:(lia) C) in Path. exact Path.
Qed.
Lemma four_from n Fb i : i+16<=cntA (S n) false ->
 from_index (S n) Fb (i+8)=four_pairs (level n) i (from_index (S n) Fb (i+16)).
Proof.
 intro I. unfold from_index.
 replace (cntA (S n) false-(i+8)) with (8+(cntA (S n) false-(i+16))) by lia.
 rewrite seq_app. replace (i+8+8) with (i+16) by lia.
 unfold four_pairs,two_in. cbn [seq List.map app].
 replace (i+6+2) with (i+8) by lia.
 replace (i+8+2) with (S (S (i+8))) by lia.
 replace (i+8+4) with (S (S (S (S (i+8))))) by lia.
 replace (S (S (i+8))+2) with (S (S (S (S (i+8))))) by lia.
 replace (S (S (S (S (i+8))))+2) with (S (S (S (S (S (S (i+8))))))) by lia.
 reflexivity.
Qed.
Definition saved_paid n Fb R i t j h src :=
 let ka:=level n in let e:=throughD ka (depthD ka) in
 let b:=i+8 in let u:=S (S t) in let w:=produced ka b u in let g:=saved_gap ka i t in
 (4100<=w /\ Z.of_nat w=cycleGap ka b (2+u)) /\
 (ccUK ka<=Z.of_nat g /\ p4 (upperP ka)<=2*Z.of_nat (afterChild ka g))%Z /\
 exists rho m, paidM ka (b+6) (S (S (2+u))) rho m /\
 src -[tm]->+ mergedM ka (from_index (S n) Fb (i+16)) (stripe ka (b+6) (S (S u))) w
   (olderGap ka g (savedRear j (trainE e h R))) rho m.
Theorem pay_saved n Fb R i t j h src :
 let ka:=level n in
 6<=ka -> 2*(2+t)+5<=i -> i+14<=12*ka -> 2+t+4<=9 ->
 i+16<=cntA (S n) false ->
 (3*p4 (upperP ka)<=Z.of_N (saved_amount ka i t))%Z -> 3<=j ->
 src -[tm]->* saved_input n Fb R i t j h -> saved_paid n Fb R i t j h src.
Proof.
 intros ka K I J T L A Y Path. unfold saved_input in Path. rewrite four_from in Path by exact L.
 destruct (through_saved ka i t (saved_amount ka i t) j (from_index (S n) Fb (i+16))
   (trainE (throughD ka (depthD ka)) h R) K I J T A Y) as (G & D & rho & b & M & Move).
 split;[exact G|]. split;[exact D|]. exists rho,b. split;[exact M|].
 eapply evstep_progress_trans;[exact Path|exact Move].
Qed.
End lin3e500_join.

Module lin3e500_rise.
Import Individual62 lin3r_rules lin3e35_kap lin3e359_return lin3e92_inv lin3e9_unit lin3e360_open lin3e366_join lin3e371_drain lin3e221_loop
 lin3e222_child lin3e223_place lin3e224_class lin3e494_front lin3e222_pair lin3e224_rear lin3e227_above lin3e497_balance lin3e500_amount lin3e500_join
 lin3e500_up lin3e492_quick lin3e497_norm lin3e224_balance lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem saved_balance ka i t s m :
 (6<=ka)%nat -> (2*(2+t)+5<=i /\ i+14<=12*ka)%nat ->
 amount_ok ka i t -> carryData ka (i+8) (S (S t)) s m ->
 Z.of_nat (afterChild ka (saved_gap ka i t))-Z.of_N (bOf (above ka) s)=
 balanced ka (remT ka i (2+t)).
Proof.
 intros K H (L & T) C.
 destruct (direct_data ka (i+8) (S (S t)) s m K ltac:(lia) C) as (_ & _ & U).
 pose proof (affine_balance ka _ (remT ka (i+8) (2+S (S t))) _ ltac:(lia) T) as V.
 unfold saved_gap. rewrite (direct_rear ka (i+8) (S (S t)) _ K ltac:(lia) L).
 unfold balanced. rewrite <-(shift_direct ka i t ltac:(lia) ltac:(unfold expOK;lia)).
 clear - V U. lia.
Qed.
Local Open Scope nat_scope.
Definition saved_rise n Fb R i t j h src :=
 let ka:=level n in let e:=throughD ka (depthD ka) in
 let b:=i+8 in let u:=S (S t) in let g:=saved_gap ka i t in
 amount_ok ka b u /\
 (p4 (upperP ka)<=2*Z.of_nat (afterChild ka g))%Z /\
 exists s m, carryData ka b u s m /\
 (Z.of_nat (afterChild ka g)-Z.of_N (bOf (above ka) s))%Z=balanced ka (remT ka i (2+t)) /\
 src -[tm]->+ ascent ka (from_index (S n) Fb (i+16)) (stripe ka (b+6) (S (S u)))
      s m g (savedRear j (trainE e h R)).
Theorem rise_saved n Fb R i t j h src d :
 let ka:=level n in
 6<=ka -> 2*(2+t)+5<=i -> i+14<=12*ka ->
 2*S (ka+d)<=P0K ka -> next_test_at ka (i+8) (2+S (S t)) d=true ->
 amount_ok ka i t -> saved_paid n Fb R i t j h src ->
 saved_rise n Fb R i t j h src.
Proof.
 intros ka K I J D T A ((W & G) & (F & Q) & rho & m & Paid & Path).
 set (b:=i+8) in *. set (u:=S (S t)) in *.
 destruct (tested_ascent ka b (2+u) d (produced ka b u) rho m (saved_gap ka i t)
   (from_index (S n) Fb (i+16)) (stripe ka (b+6) (S (S u)))
   (savedRear j (trainE (throughD ka (depthD ka)) h R)) K ltac:(clear - u;lia)
   ltac:(unfold b,u,expOK;(clear - I;lia)) ltac:(unfold b;(clear - J ka;lia)) D T W Paid G F) as (_ & s & x & C & Move).
 split;[exact (amount_from_child ka b u s x K ltac:(unfold b,u;(clear - I J ka;lia)) C)|].
 split;[exact Q|]. exists s,x. split;[exact C|].
 split;[exact (saved_balance ka i t s x K (conj I J) A C)|].
 eapply progress_trans;[exact Path|exact Move].
Qed.
End lin3e500_rise.

Module lin3e506_move.
Import Individual62 lin3r_rules lin3e35_kap lin3e9_unit lin3e360_open lin3e221_loop lin3e222_child lin3e494_front lin3e224_rear lin3e500_amount
 lin3e492_quick lin3e506_follow lin3e506_cycle lin3e227_relay.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition onStripe n Fb src i t r :=
 let ka:=level n in let b:=i+8 in let u:=S (S t) in let g:=saved_gap ka i t in
 amount_ok ka b u /\
 exists s m, carryData ka b u s m /\
 (Z.of_nat (afterChild ka g)-Z.of_N (bOf (above ka) s))%Z=balanceAt ka i t /\
 src -[tm]->+ ascent ka (from_index (S n) Fb (i+16)) (stripe ka (b+6) (S (S u))) s m g r.
Definition stripeGate ka b u :=
 let j:=b+8 in let t:=S (S u) in
 lowerTrail ka j t /\ lowerCycle ka j t /\
 exists d, 2*S (ka+d)<=P0K ka /\ next_test_at ka j (2+t) d=true.
End lin3e506_move.

Module lin3e506_walk.
Import lin3r_rules lin3r_round lin3b1_jump lin3w_episodes lin3s3_ret lin3e9_unit lin3e9_inv lin3e494_front lin3e486_front lin3e494_place
 lin3e222_child lin3e223_place lin3e223_token lin3e506_follow lin3e20_zone lin3e20_asc lin3b2_rle lin3e9_ret lin3e30_carry lin3e13_turn lin3e506_wipe
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma walk_stripe ka b t X l r Bs a Rr :
 6<=ka -> 2*(2+t)+5<=b+2<=12*ka -> lowerTrail ka (b+2) t ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z ->
 ge2 Bs -> (2<=a)%N ->
 gapsR Bs ([S0]^^(N.to_nat (a-2)) *> den Rr 0inf) = [S0]^^(N.to_nat (X-2)) *> r ->
 let i:=b+2 in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 Walk (ls (two_in ka b l) (btoks (stripe ka b t))) Bs a Rr
   -[tm]->+ placed ka i (S t) l w r.
Proof.
 intros K F J U B V R i w.
 set (k:=N.to_nat (a-2)).
 set (W:=repeat Tp (S k)).
 assert (D:rs (tl0 (lin3w_episodes.fw (btoks Bs) W)) (den Rr 0inf) =
   [S0]^^(N.to_nat (X-2)) *> r).
 { rewrite walk_blocks by (exact B || reflexivity).
   change (gapsR Bs (rs (repeat Tp k) (den Rr 0inf))=[S0]^^(N.to_nat (X-2)) *> r).
   rewrite lin3d40_hp.rs_rep. exact R. }
 destruct (place_under ka b t X l r (btoks Bs) W (den Rr 0inf)
   K F J U (btoks_ge2 Bs B) eq_refl D) as (T & _ & P).
 split;[exact T|].
 unfold Walk. rewrite <-ls_app3.
 replace (N.to_nat a) with (S (S k)) by (unfold k;lia).
 unfold lin3w_wipe.CHr,W in P. rewrite lin3d40_hp.rs_rep in P. exact P.
Qed.
Theorem stripe_asc ka b t l s m g d z X z' Rt :
 6<=ka -> 2*(2+t)+5<=b+2<=12*ka -> lowerTrail ka (b+2) t ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z ->
 (s<=2*LpN (above ka))%N ->
 (Z.of_nat (afterChild ka g)-Z.of_N (bOf (above ka) s)=d)%Z ->
 AscV (upperP ka) (Z.of_N (bigToken s m)) d z X z' ->
 let i:=b+2 in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 ascent ka (two_in ka b l) (stripe ka b t) s m g (denZ (upperP ka) z Rt) -[tm]->+
 placed ka i (S t) l w (denZ (upperP ka) z' Rt).
Proof.
 intros K F J U T D H i w. rewrite upperSize in T,D.
 set (G:=N.of_nat (afterChild ka g)).
 destruct (H s m G T eq_refl ltac:(unfold G;lia) Rt [])
    as (Gs & R1 & Bs & s1 & m1 & Ge & BN & a & Rr & Z0 & (B & _ & P) & Q & R).
 rewrite !app_nil_r in Q.
 set (L:=ls (two_in ka b l) (btoks (stripe ka b t))).
 destruct (end_run L _ _ _ _ _ _ _ _ _ Q B) as (C & V & Y).
 destruct (walk_stripe ka b t X l _ _ _ _ K F J U V Y R) as (O & Run).
 split;[exact O|].
 specialize (P L (den R1 0inf)).
 unfold G in P. rewrite Nat2N.id,lin3d31_orbit.phiO_N in P.
 unfold ascent,denZ. rewrite Z0,trailRuns_den,upperSize.
 exact (evstep_progress_trans _ _ _ _ P (progress_trans _ _ _ _ C Run)).
Qed.
End lin3e506_walk.

Module lin3e525_young.
Import lin3r_rules lin3e9_unit lin3e20_zone lin3e30_carry lin3e223_place lin3e227_relay lin3e221_loop lin3e137_cnt lin3e506_move lin3e500_amount
 lin3e500_rise lin3e500_join lin3e222_child lin3e224_rear lin3e360_open lin3e506_cycle lin3e494_front lin3e506_walk lin3e223_token lin3e486_front
 lin3e500_up lin3e213_pair lin3e92_inv lin3e222_pair.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.c2K balanceAt lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e38_k2.kap2K KR lin3e27_merge.OGc
 lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
Definition young n Fb i t r c :=
 let ka:=level n in let b:=i+8 in let u:=S (S t) in let g:=lin3e500_amount.saved_gap ka i t in
 amount_ok ka b u /\
 exists s m, carryData ka b u s m /\
 (Z.of_nat (afterChild ka g)-Z.of_N (bOf (above ka) s))%Z=balanceAt ka i t /\
 c=ascent ka (from_index (S n) Fb (i+16)) (stripe ka (b+6) (S (S u))) s m g r.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL
 lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP.
Theorem young_move n Fb src i t z z' R :
 let ka:=level n in let b:=i+8 in let u:=S (S t) in
 6<=ka -> 2*(2+t)+5<=i -> b+14<=12*ka -> b+16<=cntA (S n) false ->
 stripeGate ka b u ->
 young n Fb i t (denZ (upperP ka) z R) src ->
 (forall X:N, AscV (upperP ka) (Z.of_N X) (balanceAt ka i t) z X z') ->
 exists dst, src -[tm]->+ dst /\ young n Fb b u (denZ (upperP ka) z' R) dst /\
 exists a x, carryData ka b u a x.
Proof.
 intros ka b u K I J Count (Tr & Cy & d & H & Test) (A & s & m & C & V & Path) Asc.
 set (j:=b+8) in *. set (e:=S (S u)) in *.
 set (r:=denZ (upperP ka) z' R).
 assert (D:2*(2+u)+5<=b /\ b+6<=12*ka) by (unfold b,u in *;(clear - I J ka;lia)).
 pose proof (saved_exact ka b u s m K D C) as X.
 pose proof (Asc (bigToken s m)) as Y. rewrite X in Y at 2.
 replace (i+16) with (b+8) in Path by (unfold b;lia).
 rewrite (four_from n Fb b Count) in Path.
 set (l:=from_index (S n) Fb (b+16)).
 set (L:=two_in ka j (two_in ka (j+2) (two_in ka (j+4) l))).
 destruct (stripe_asc ka (b+6) e L s m (lin3e500_amount.saved_gap ka i t) _ _ _ _ R
   K ltac:(unfold e;lia) ltac:(replace (b+6+2) with j by (unfold j;lia);exact Tr)
   (proj1 A) (proj1 C) V Y) as (F & Move).
 replace (b+6+2) with j in F,Move by (unfold j;lia).
 assert (Z:S (S (sizeM ka))<=upperP ka)
  by (rewrite (proj1 (sizes_upper ka));unfold sizeM,PEof;lia).
 destruct (full_cycle ka j e (lowerGap ka j e (saved_amount ka b u)) l r (upperP ka)
   K ltac:(unfold j,e;lia) ltac:(unfold j;lia) Cy Z F)
   as ((W & G) & (B & _) & rho & a & Pay & Run).
 destruct (tested_ascent ka j (2+e) d (produced ka j e) rho a (lin3e500_amount.saved_gap ka b u)
   l (stripe ka (j+6) (S (S e))) r K ltac:(clear - e;lia)
   ltac:(unfold expOK,j,e;(clear - I b u;lia)) ltac:(unfold j;(clear - J b ka;lia)) H Test W Pay G B)
   as (_ & s' & x & C' & End).
 rewrite Path. eexists. split;[exact (progress_trans _ _ _ _ Move (progress_trans _ _ _ _ Run End))|].
 split;[|exists s,m;exact C].
 split;[exact (amount_from_child ka j e s' x K ltac:(unfold j,e;(clear - D J b ka u;lia)) C')|].
 exists s',x. split;[exact C'|].
 split;[exact (saved_balance ka b u s' x K (conj (proj1 D) J) A C')|].
 reflexivity.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK
 lin3e223_place.upperP.
End lin3e525_young.

Module lin3h05_origin.
Import Individual62 lin3e96_ind lin3e36_resK lin3e137_cnt lin3e223_place lin3r_rules lin3e20_zone lin3e221_loop lin3e223_cycle lin3e224_class
 lin3e224_margin lin3e227_relay lin3e368_origin lin3e369_relay lin3e502_date lin3e525_young.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition mature n Fb Q r c :=
 RelayAt n false (18+4*Q) (20+8*Q) (3+2*Q) (Lres (S n) Fb) r c.
Definition freeAt n Fb R Q z c :=
 let ka:=level n in let r:=denZ (upperP ka) z R in
 if Q <? first_date ka then young n Fb (20+8*Q) (3+2*Q) r c
 else mature n Fb Q r c.
Definition pairsO (o:bool) Q := 18-2*origin o+4*Q.
Definition indexO (o:bool) Q := 20-3*origin o+8*Q.
Definition countO (o:bool) Q := 3-origin o+2*Q.
Definition first_dateO (o:bool) ka := (2*origin o+(ka-12))/8.
Definition atDateO o ka Q := balanceAt ka (indexO o Q) (countO o Q).
Definition roomAtO o n Q :=
 2*pairsO o (S Q)<=cntA (S n) o /\
 margin (level n) (indexO o Q+8*2) (countO o Q+2*2).
Definition matureO o n Fb Q r c :=
 RelayAt n o (pairsO o Q) (indexO o Q) (countO o Q) (Lres (S n) Fb) r c.
Definition freeAtO o n Fb R Q z c :=
 let ka:=level n in let r:=denZ (upperP ka) z R in
 if Q <? first_dateO o ka then young n Fb (indexO o Q) (countO o Q) r c
 else matureO o n Fb Q r c.
Lemma pairs_regular Q : pairsO false Q=18+4*Q. Proof. reflexivity. Qed.
Lemma index_regular Q : indexO false Q=20+8*Q. Proof. reflexivity. Qed.
Lemma count_regular Q : countO false Q=3+2*Q. Proof. reflexivity. Qed.
Lemma first_regular ka : first_dateO false ka=first_date ka. Proof. reflexivity. Qed.
Lemma mature_regular n Fb Q r c : matureO false n Fb Q r c=mature n Fb Q r c.
Proof. unfold matureO,mature. rewrite pairs_regular,index_regular,count_regular. reflexivity. Qed.
Lemma free_regular n Fb R Q z c : freeAtO false n Fb R Q z c=freeAt n Fb R Q z c.
Proof.
 unfold freeAtO,freeAt. cbv zeta. rewrite first_regular,index_regular,count_regular,mature_regular.
 reflexivity.
Qed.
Lemma index_line o Q : relayIndex o (pairsO o Q) (indexO o Q).
Proof. unfold relayIndex,firstIndex,pairsO,indexO. destruct o;cbn [origin];lia. Qed.
Lemma on_line o Q : indexO o Q=8+origin o+4*countO o Q.
Proof. unfold indexO,countO. destruct o;cbn [origin];lia. Qed.
Lemma next_date o Q :
 pairsO o (S Q)=fourMore (pairsO o Q) /\ indexO o (S Q)=nextEight (indexO o Q) /\
 countO o (S Q)=twoExtra (countO o Q).
Proof. unfold pairsO,indexO,countO,fourMore,nextEight,twoExtra. destruct o;cbn [origin];lia. Qed.
Lemma correct_dateO o ka Q : first_dateO o ka<=Q <-> ka+2*origin o<=19+8*Q \/ ka<=12 /\ 2*origin o<8*S Q.
Proof.
 unfold first_dateO. pose proof (Nat.div_mod (2*origin o+(ka-12)) 8 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (2*origin o+(ka-12)) 8 ltac:(lia)). destruct o;cbn [origin] in *;lia.
Qed.
Lemma current_rangeO o ka Q : first_dateO o ka<=Q -> largeExp ka (indexO o Q) (countO o Q).
Proof. rewrite correct_dateO. unfold largeExp,indexO,countO. destruct o;cbn [origin];lia. Qed.
Lemma free_mature o n Fb R Q z c : first_dateO o (level n)<=Q ->
 freeAtO o n Fb R Q z c=matureO o n Fb Q (denZ (upperP (level n)) z R) c.
Proof. intro H. unfold freeAtO. rewrite (proj2 (Nat.ltb_ge _ _) H). reflexivity. Qed.
Theorem mature_step o n Fb Q nn z z' Rt c :
 let ka:=level n in
 2*pairsO o (S Q)<=cntA (S n) o -> fitsK ka nn -> pairBase ka o (pairsO o Q)+10<=nn ->
 gates ka (indexO o (S (S Q))) (countO o (S (S Q))) ->
 upperStep ka (indexO o Q) (countO o Q) z z' ->
 matureO o n Fb Q (denZ (upperP ka) z Rt) c ->
 exists dst, c -[tm]->+ dst /\ matureO o n Fb (S Q) (denZ (upperP ka) z' Rt) dst.
Proof.
 intros ka J F Y G U M. unfold matureO in *.
 destruct (next_date o Q) as (E1 & E2 & E3). destruct (next_date o (S Q)) as (_ & E4 & E5).
 rewrite E1 in J |- *. rewrite E2 in E4 |- *. rewrite E3 in E5 |- *. rewrite E4,E5 in G.
 destruct (relay_both n o _ _ _ nn _ z z' Rt c J F Y G U M) as (mid & dst & w & _ & P & P2 & Next).
 exists dst. exact (conj (progress_trans _ _ _ _ P P2) Next).
Qed.
End lin3h05_origin.

Module lin3h15_base.
Import lin3e9_inv lin3e38_k2 lin3e227_relay lin3e224_class lin3e495_class lin3e259_block lin3e368_origin lin3e374_dates lin3h05_origin.
Local Open Scope nat_scope.
Class Line := irr : bool.
Section Line.
Context {L : Line}.
Definition lineOg : nat := origin irr.
Lemma origin_range : lineOg<=1 /\ origin irr=lineOg.
Proof. unfold lineOg,origin. destruct irr; split; (lia||reflexivity). Qed.
End Line.
Section Pair.
Context {L : Line}.
Lemma dated_indices Q :
 indexB irr 2 Q=12+8*S Q-3*lineOg /\ waitB irr 2 Q=1+2*S Q-lineOg.
Proof. unfold lineOg,indexB,waitB,origin,indexAt,waitingAt,pairsAt. destruct irr; lia. Qed.
End Pair.
Section Class.
Context {L : Line}.
Definition first_date ka := first_dateO irr ka.
Lemma correct_date ka Q : first_date ka<=Q <-> ka+2*lineOg<=19+8*Q \/ ka<=12 /\ 2*lineOg<8*S Q.
Proof. apply correct_dateO. Qed.
Theorem class_date ka Q : 6<=ka ->
 ((remB ka irr 2 Q mod mZ (ka+5)=c2K ka)%Z <-> first_date ka<=Q).
Proof.
 intro K. unfold remB,balanceAt. rewrite upper_class_exact.
 - rewrite correct_date. unfold largeExp. rewrite (proj1 (dated_indices Q)),(proj2 (dated_indices Q)).
   pose proof origin_range. lia.
 - lia.
 - unfold shift_exp. rewrite (proj1 (dated_indices Q)),(proj2 (dated_indices Q)). pose proof origin_range. lia.
Qed.
End Class.
Section Mature.
Context {L : Line}.
Definition matureLine ka := irr=false \/ ka<=17.
Lemma mature_first ka : matureLine ka -> ka<20 -> first_date ka=0.
Proof.
 unfold matureLine,first_date,first_dateO,origin. intros M K. apply Nat.div_small.
 destruct irr;[destruct M as [M|M];[discriminate|lia]|lia].
Qed.
End Mature.
End lin3h15_base.

Module lin3h15_e504_hist.
Import Znumtheory lin3e27_geo lin3e38_k2 lin3e92_inv lin3e374_dates lin3e499_align lin3e504_age lin3e259_trail lin3e257_measured lin3e257_exit
 lin3h15_base.
Local Open Scope Z_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Local Notation dated_indices := (@lin3h15_base.dated_indices LINE_).
Definition due ka Q := remB ka irr 2 Q.
Definition old ka Q j := aged ka j (due ka (Q-S j)).
Lemma due_step ka Q : (6<=ka)%nat ->
 due ka (S Q)=lam2*due ka Q+kap2K ka.
Proof.
 pose proof origin_range as OR_.
 intro K. unfold due,remB.
 destruct (dated_indices (S Q)) as (A & B). destruct (dated_indices Q) as (C & D).
 replace (indexB irr 2 (S Q)) with (indexB irr 2 Q+8)%nat by lia.
 replace (waitB irr 2 (S Q)) with (S (S (waitB irr 2 Q))) by lia.
 apply row_value;[exact K|]. rewrite C,D. unfold expOK. lia.
Qed.
Lemma due_mass ka j Q : (6<=ka)%nat ->
 vL lam2 (kap2K ka) (due ka (j+Q))=
 lam2^Z.of_nat j*vL lam2 (kap2K ka) (due ka Q).
Proof.
 intro K. induction j as [|j IH].
 - change (vL lam2 (kap2K ka) (due ka Q)=1*vL lam2 (kap2K ka) (due ka Q)). lia.
 - rewrite Nat.add_succ_l,due_step by exact K.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
   rewrite <-Z.mul_assoc,<-IH. unfold vL,lam2. lia.
Qed.
Lemma show_mass ka Q j : (6<=ka)%nat -> (j<Q)%nat ->
 muL lam2^Z.of_nat j*vL lam2 (kap2K ka) (due ka (Q-1))=
 lam2^Z.of_nat j*vL lam2 (kap2K ka) (old ka Q j).
Proof.
 intros K J. unfold old. rewrite aged_mass.
 replace (Q-1)%nat with (j+(Q-S j))%nat by lia.
 rewrite due_mass by exact K. rewrite !Z.mul_assoc. f_equal. apply Z.mul_comm.
Qed.
Theorem written_value ka Q j :
 (6<=ka)%nat -> (j<Q)%nat ->
 trailAt (lowD ka 3) (due ka Q) j=old ka Q j.
Proof.
 intros K J.
 change (exitR lam2 (kap2K ka) ((due ka Q-kap2K ka)/lam2) j=old ka Q j).
 replace ((due ka Q-kap2K ka)/lam2) with (due ka (Q-1)).
 2:{ symmetry. apply exact_quotient;[unfold lam2;lia|].
     pose proof (due_step ka (Q-1) K) as T. replace (S (Q-1)) with Q in T by lia. lia. }
 unfold exitR. rewrite (show_mass ka Q j K J).
 rewrite Z.mul_comm,Z.div_mul by (apply Z.pow_nonzero;unfold lam2;lia).
 apply exact_quotient;[unfold lam2;lia|]. unfold vL. lia.
Qed.
End Line.
End lin3h15_e504_hist.

Module lin3e504_hist.
Local Open Scope nat_scope.
Notation due := (@lin3h15_e504_hist.due false).
Notation old := (@lin3h15_e504_hist.old false).
Notation due_step := (@lin3h15_e504_hist.due_step false).
Notation due_mass := (@lin3h15_e504_hist.due_mass false).
Notation written_value := (@lin3h15_e504_hist.written_value false).
End lin3e504_hist.

Module lin3h15_e504_class.
Import Znumtheory lin3e504_age lin3e259_trail lin3e257_measured lin3h15_base lin3h15_e504_hist.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition standard ka x := (x mod lin3e9_inv.mZ (ka+5)=lin3e38_k2.c2K ka)%Z.
Section Line.
Context {LINE_ : Line}.
Local Notation class_date := (@lin3h15_base.class_date LINE_).
Local Notation written_value := (@lin3h15_e504_hist.written_value LINE_).
Definition writes ka Q m := map (trailAt (lowD ka 3) (due ka Q)) (seq 0 m).
Theorem marker_class ka Q j :
 6<=ka -> j<Q ->
 (standard ka (trailAt (lowD ka 3) (due ka Q) j) <-> first_date ka+S j<=Q).
Proof.
 intros K J. unfold standard. rewrite written_value by assumption.
 unfold old. rewrite aged_class by lia. unfold due. rewrite class_date by exact K. lia.
Qed.
Local Opaque lin3e38_k2.c2K lin3e227_relay.balanceAt.
End Line.
End lin3h15_e504_class.

Module lin3e504_class.
Import Znumtheory lin3e9_inv lin3e38_k2 lin3e502_date lin3e504_age lin3e259_trail lin3e257_measured lin3e504_hist.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Notation writes := (@lin3h15_e504_class.writes false).
Notation standard := lin3h15_e504_class.standard.
Theorem marker_class ka Q j :
 6<=ka -> j<Q ->
 (standard ka (trailAt (lowD ka 3) (due ka Q) j) <-> first_date ka+S j<=Q).
Proof. exact (@lin3h15_e504_class.marker_class false ka Q j). Qed.
Local Opaque c2K lin3e227_relay.balanceAt.
End lin3e504_class.

Module lin3h15_e504_update.
Import Znumtheory lin3e27_geo lin3e38_k2 lin3e504_age lin3e259_trail lin3e257_measured lin3e34_tr lin3e8_arith lin3e9_unit lin3h15_base
 lin3h15_e504_hist lin3h15_e504_class.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K c2K lin3e227_relay.balanceAt.
Lemma aged_scale ka j r :
 lin3e504_age.aged ka j (lin3e27_geo.lam2*r+lin3e38_k2.kap2K ka)=lin3e27_geo.lam2*lin3e504_age.aged ka j r+lin3e38_k2.kap2K ka.
Proof.
 induction j as [|j IH];[reflexivity|].
 change (lin3e27_geo.muL lin3e27_geo.lam2*lin3e504_age.aged ka j (lin3e27_geo.lam2*r+lin3e38_k2.kap2K ka)+4*lin3e38_k2.kap2K ka=
   lin3e27_geo.lam2*(lin3e27_geo.muL lin3e27_geo.lam2*lin3e504_age.aged ka j r+4*lin3e38_k2.kap2K ka)+lin3e38_k2.kap2K ka).
 rewrite IH. unfold lin3e27_geo.muL. ring.
Qed.
Section Line.
Context {LINE_ : Line}.
Local Notation due_step := (@lin3h15_e504_hist.due_step LINE_).
Local Notation written_value := (@lin3h15_e504_hist.written_value LINE_).
Definition mark ka Q := trailAt (lowD ka 3) (due ka Q).
Lemma first_mark ka Q : (6<=ka)%nat -> mark ka (S Q) 0=due ka Q.
Proof.
 intro K. unfold mark. rewrite written_value by lia. unfold old.
 replace (S Q-1)%nat with Q by lia. reflexivity.
Qed.
Theorem advance_mark ka Q j :
 (6<=ka)%nat -> (j<Q)%nat ->
 mark ka (S Q) (S j)=4*mark ka (S Q) j-3*mark ka Q j.
Proof.
 intros K J. unfold mark. rewrite !written_value by lia. unfold old.
 replace (S Q-S (S j))%nat with (Q-S j)%nat by lia.
 replace (S Q-S j)%nat with (S (Q-S j)) by lia.
 rewrite (due_step ka (Q-S j) K),aged_scale.
 set (x:=due ka (Q-S j)).
 change (muL lam2*aged ka j x+4*kap2K ka=4*(lam2*aged ka j x+kap2K ka)-3*aged ka j x).
 unfold muL. ring.
Qed.
Lemma scan_marks ka Q t j m :
 (6<=ka)%nat -> (j+m<=Q)%nat ->
 trR t (mark ka (S Q) j) (map (gOut t) (map (mark ka Q) (seq j m)))=
 map (mark ka (S Q)) (seq j (S m)).
Proof.
 intros K. revert j. induction m as [|m IH];intros j J;[reflexivity|].
 cbn [seq map trR]. f_equal.
 replace (gOut t (mark ka Q j)+4*mark ka (S Q) j-t) with (mark ka (S Q) (S j))
   by (rewrite advance_mark by lia;unfold gOut;lia).
 apply (IH (S j));lia.
Qed.
Theorem rewrite_row ka Q m P : (6<=ka)%nat -> (m<=Q)%nat ->
 newL P (due ka Q) (writes ka Q m)=writes ka (S Q) (S m).
Proof.
 intros K M. pose proof (scan_marks ka Q (KR P) 0 m K M) as T.
 rewrite first_mark in T by exact K. exact T.
Qed.
Theorem drop_row ka Q m P : (6<=ka)%nat -> (m<=Q)%nat ->
 removelast (newL P (due ka Q) (writes ka Q m))=writes ka (S Q) m.
Proof.
 intros K M. rewrite rewrite_row by assumption. unfold writes.
 rewrite seq_S,map_app. apply removelast_last.
Qed.
End Line.
End lin3h15_e504_update.

Module lin3h15_e504_band.
Import Znumtheory lin3e27_geo lin3e38_k2 lin3e92_inv lin3e227_relay lin3e374_dates lin3e504_age lin3e259_trail lin3e257_measured lin3e498_band
 lin3h15_base lin3h15_e504_hist.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K c2K.
Lemma two_rates j :
 1<=lin3e27_geo.muL lin3e27_geo.lam2^Z.of_nat j<=lin3e27_geo.lam2^Z.of_nat (j+j).
Proof.
 split.
 - pose proof (Z.pow_pos_nonneg (lin3e27_geo.muL lin3e27_geo.lam2) (Z.of_nat j) ltac:(unfold lin3e27_geo.muL,lin3e27_geo.lam2;lia) ltac:(lia)). lia.
 - replace (Z.of_nat (j+j)) with (2*Z.of_nat j) by lia.
   rewrite Z.pow_mul_r by lia. apply Z.pow_le_mono_l;unfold lin3e27_geo.muL,lin3e27_geo.lam2;lia.
Qed.
Lemma band_max ka r : lin3e498_band.highBand ka r -> r<=lin3e38_fin.M2K ka.
Proof.
 intros (_ & [_ H] & _). unfold lin3e38_fin.M2K. apply Z.div_le_lower_bound;[lia|].
 unfold lin3e38_fin.D02K,lin3e223_place.upperP in H. lia.
Qed.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Local Notation dated_indices := (@lin3h15_base.dated_indices LINE_).
Local Notation due_mass := (@lin3h15_e504_hist.due_mass LINE_).
Local Notation written_value := (@lin3h15_e504_hist.written_value LINE_).
Lemma due_band ka Q :
 (6<=ka)%nat -> (40+8*Q<=12*ka)%nat -> highBand ka (due ka Q).
Proof.
 pose proof origin_range as OR_.
 intros K H. unfold due,remB,balanceAt. apply early_band;[exact K| |].
 - destruct (dated_indices Q) as (E & F). unfold expOK. lia.
 - rewrite (proj1 (dated_indices Q)). lia.
Qed.
Local Opaque balanceAt.
Lemma aged_band ka Q j :
 (6<=ka)%nat -> (40+8*((j+j)+Q)<=12*ka)%nat ->
 highBand ka (aged ka j (due ka Q)).
Proof.
 intros K H. destruct (due_band ka Q K ltac:(lia)) as (L & [D _] & V).
 destruct (due_band ka (j+j+Q) K H) as (_ & [_ U] & _).
 assert (A:vL lam2 (kap2K ka) (due ka Q)<=vL lam2 (kap2K ka) (aged ka j (due ka Q))<=
   vL lam2 (kap2K ka) (due ka (j+j+Q))).
 { rewrite aged_mass,due_mass by exact K. destruct (two_rates j) as (P & R).
   split;[rewrite <-Z.mul_1_l at 1|];apply Z.mul_le_mono_nonneg_r;assumption. }
 unfold highBand. unfold vL,lam2 in *. lia.
Qed.
Theorem written_band ka Q j :
 (6<=ka)%nat -> (40+16*Q<=12*ka)%nat -> (j<Q)%nat ->
 highBand ka (trailAt (lowD ka 3) (due ka Q) j).
Proof.
 intros K H J. rewrite written_value by assumption. unfold old. apply aged_band;lia.
Qed.
End Line.
End lin3h15_e504_band.

Module lin3e504_band.
Local Open Scope nat_scope.
Notation due_band := (@lin3h15_e504_band.due_band false).
Notation aged_band := (@lin3h15_e504_band.aged_band false).
Notation band_max := lin3h15_e504_band.band_max.
End lin3e504_band.

Module lin3h15_e505_pay.
Import lin3e27_geo lin3e34_tr lin3e503_land lin3e505_cross lin3e504_band lin3e223_place lin3e38_fin lin3e38_k2 lin3e257_exit lin3e257_gate
 lin3e257_measured lin3e259_trail lin3h15_base lin3h15_e504_hist lin3h15_e504_class lin3h15_e504_update lin3h15_e504_band.
Local Open Scope Z_scope.
Local Opaque kap2K c2K.
Section Line.
Context {LINE_ : Line}.
Local Notation due_step := (@lin3h15_e504_hist.due_step LINE_).
Local Notation rewrite_row := (@lin3h15_e504_update.rewrite_row LINE_).
Local Notation written_band := (@lin3h15_e504_band.written_band LINE_).
Definition exitPay ka Q m := outR (lowD ka 3) (due ka Q) m.
Theorem mark_out ka Q j : (6<=ka)%nat ->
 mark ka (S Q) j=exitPay ka Q j.
Proof.
 intro K. unfold mark,trailAt,exitPay. f_equal.
 change ((due ka (S Q)-kap2K ka)/lam2=due ka Q).
 apply exact_quotient;[unfold lam2;lia|]. rewrite due_step by exact K. lia.
Qed.
Lemma last_out ka Q m : (6<=ka)%nat -> (m<=Q)%nat ->
 last (newL (upperP ka) (due ka Q) (writes ka Q m)) 0=exitPay ka Q m.
Proof.
 intros K M. rewrite rewrite_row by assumption.
 unfold writes. rewrite seq_S,map_app. cbn [map]. rewrite last_last. exact (mark_out ka Q m K).
Qed.
Definition canLand ka Q m :=
 forall j, (j<=m)%nat -> full_land (upperP ka) (Z.to_N (exitPay ka Q j)).
Theorem safe_row ka Q m :
 (6<=ka)%nat -> (40+16*S Q<=12*ka)%nat -> (m<=Q)%nat -> canLand ka Q m ->
 legal (upperP ka) (lo2K ka) (M2K ka) (due ka Q) (writes ka Q m).
Proof.
 intros K H M A. split.
 - unfold writes. rewrite Forall_map,Forall_forall. intros j J. apply in_seq in J.
   pose proof (written_band ka Q j K ltac:(lia) ltac:(lia)) as B.
   exact (conj (proj1 B) (band_max _ _ B)).
 - rewrite rewrite_row by assumption. unfold writes. rewrite Forall_map,Forall_forall.
   intros j J. apply in_seq in J.
   pose proof (written_band ka (S Q) j K H ltac:(lia)) as B.
   split;[exact (conj (proj1 B) (band_max _ _ B))|].
   specialize (A j ltac:(lia)). rewrite <-(mark_out ka Q j K) in A. exact A.
Qed.
End Line.
End lin3h15_e505_pay.

Module lin3h15_e505_step.
Import lin3e20_zone lin3e30_carry lin3e34_tr lin3e503_direct lin3e505_raw lin3e223_place lin3e38_fin lin3e257_budget lin3e257_measured lin3h15_base
 lin3h15_e504_hist lin3h15_e504_class lin3h15_e504_update lin3h15_e505_pay.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Section Line.
Context {LINE_ : Line}.
Local Notation rewrite_row := (@lin3h15_e504_update.rewrite_row LINE_).
Local Notation drop_row := (@lin3h15_e504_update.drop_row LINE_).
Local Notation last_out := (@lin3h15_e505_pay.last_out LINE_).
Local Notation safe_row := (@lin3h15_e505_pay.safe_row LINE_).
Definition frame ka Q (v:fields) : lst :=
 let '(m,G,a,b):=v in (writes ka Q m,G,a,b).
Definition line ka Q v z := lvOf (upperP ka) (frame ka Q v)::z.
Definition fundsAt ka Q v := lin3e34_tr.GI (upperP ka) (M2K ka) (frame ka Q v).
Definition advance ka Q v := localNext (lowD ka 3) (due ka Q) v.
Definition moved ka Q v z z' :=
 let w:=advance ka Q v in
 fundsAt ka (S Q) w /\
 forall X, AscV (upperP ka) X (due ka Q) (line ka Q v z)
         (Z.to_N X) (line ka (S Q) w z').
Lemma move_place ka Q m G b z :
 (6<=ka)%nat -> (40+16*S Q<=12*ka)%nat -> (m<=Q)%nat ->
 fundsAt ka Q (m,G,None,b) -> canLand ka Q m ->
 moved ka Q (m,G,None,b) z z.
Proof.
 intros K H M B A. pose proof (safe_row ka Q m K H M A) as L.
 set (P:=upperP ka) in *.
 assert (P4:(4<=P)%nat) by (unfold P,upperP,Pnx;lia).
 pose proof (lvk2_K ka ltac:(lia)) as V. fold (upperP ka) P in V.
 pose proof (fun X=>raw_place P _ _ _ _ _ _ _ _ _ V P4 X _ _ G b z B L) as T.
 cbv zeta in T. fold (upperP ka) in T. unfold P in T.
 rewrite (last_out ka Q m K M),rewrite_row in T by assumption.
 split;[exact (proj2 (T 0))|intro X;exact (proj1 (T X))].
Qed.
Lemma move_merge ka Q m G g z :
 (6<=ka)%nat -> (40+16*S Q<=12*ka)%nat -> (m<=Q)%nat ->
 fundsAt ka Q (m,G,Some g,None) -> canLand ka Q m ->
 merge_test (upperP ka) (D02K ka) (exitPay ka Q m) ->
 moved ka Q (m,G,Some g,None) z z.
Proof.
 intros K H M B A F. pose proof (safe_row ka Q m K H M A) as L.
 set (P:=upperP ka) in *.
 assert (P4:(4<=P)%nat) by (unfold P,upperP,Pnx;lia).
 pose proof (lvk2_K ka ltac:(lia)) as V. fold (upperP ka) P in V.
 destruct B as (E & B). subst G.
 pose proof (fun X=>raw_merge P _ _ _ _ _ _ _ _ _ V P4 X _ _ g z (conj eq_refl B) L) as T.
 cbv zeta in T. unfold P in T.
 rewrite (last_out ka Q m K M),drop_row in T by assumption.
 split;[exact (proj2 (T 0 F))|intro X;exact (proj1 (T X F))].
Qed.
End Line.
End lin3h15_e505_step.

Module lin3e505_step.
Import lin3e20_zone lin3e30_carry lin3e34_tr lin3e504_hist lin3e504_class lin3e223_place lin3e38_fin lin3e257_div lin3e257_budget lin3e257_measured
 lin3e230_cost.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Notation line := (@lin3h15_e505_step.line false).
Notation fundsAt := (@lin3h15_e505_step.fundsAt false).
Notation advance := (@lin3h15_e505_step.advance false).
Definition emit P x g gf z z' :=
 AscV (Pnx P) (token P x g) (thirdGap P gf-bill P x g/15) z (Z.to_N (token P x g)) z'.
End lin3e505_step.

Module lin3h15_e505_clock.
Import lin3e257_measured lin3e257_forget lin3e259_index lin3h15_base lin3h15_e504_hist lin3h15_e505_step.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
Definition ordinary Q v := lin3e257_forget.phaseR v=lin3e259_index.clockAt Q /\ lin3e257_forget.markers v=lin3e259_index.markerAt 2 Q.
Lemma old_enough Q v : ordinary Q v -> lin3e257_forget.markers v<=Q.
Proof.
 intros [_ E]. rewrite E. unfold lin3e259_index.markerAt. pose proof (Nat.Div0.mul_div_le (Q+1) 2). lia.
Qed.
Section Line.
Context {LINE_ : Line}.
Lemma next_ordinary ka Q v : ordinary Q v -> ordinary (S Q) (advance ka Q v).
Proof.
 intros [A B]. pose proof (markers_at (lowD ka 3) (due ka Q) v 1) as L.
 pose proof (phase_at (lowD ka 3) (due ka Q) v 1) as F.
 rewrite A,B,marker_add,Nat.add_1_r in L. rewrite A in F.
 unfold clockAt in F. rewrite Nat.add_mod_idemp_l,Nat.add_1_r in F by lia.
 exact (conj F L).
Qed.
End Line.
End lin3h15_e505_clock.

Module lin3e505_clock.
Import lin3e504_hist lin3e257_measured lin3e257_forget lin3e505_step lin3e502_date lin3e259_index lin3e504_shape lin3e369_depth lin3e368_origin
 lin3e228_loop lin3e224_class lin3e224_margin lin3e221_next lin3e92_crossz lin3e221_loop lin3e36_resK.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
Notation next_ordinary := (@lin3h15_e505_clock.next_ordinary false).
Notation old_enough := lin3h15_e505_clock.old_enough.
Notation ordinary := lin3h15_e505_clock.ordinary.
Lemma lower_room n Q :
 let ka:=level n in 20<=ka -> first_date ka<=Q -> 2*Q<=ka+2 ->
 fitsK ka (pairBase ka false (18+4*Q)+10).
Proof.
 intros ka K L H. destruct (date_gates n Q K H L) as (I & _ & A & _).
 apply (window_both ka false _ _ (3+2*Q) 5 I A).
 apply correct_date in L. pose proof (pK_big ka ltac:(lia)).
 unfold window,largeExp,margin,smallIndex. lia.
Qed.
End lin3e505_clock.

Module lin3h15_e505_turn.
Import lin3e503_land lin3e503_direct lin3e223_place lin3e38_fin lin3e257_budget lin3e503_class lin3e503_high lin3h15_base lin3h15_e504_class
 lin3h15_e504_band lin3h15_e505_pay.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
Section Line.
Context {LINE_ : Line}.
Local Notation marker_class := (@lin3h15_e504_class.marker_class LINE_).
Local Notation written_band := (@lin3h15_e504_band.written_band LINE_).
Local Notation mark_out := (@lin3h15_e505_pay.mark_out LINE_).
Definition legacy ka Q (v:fields) :=
 let '(m,G,a,b):=v in
 (forall j, j<=m -> Q<first_date ka+j ->
   full_land (upperP ka) (Z.to_N (exitPay ka Q j))) /\
 match a with
 | None=>True
 | Some _=> Q<first_date ka+m -> merge_test (upperP ka) (D02K ka) (exitPay ka Q m)
 end.
Lemma paid_since ka Q j :
 6<=ka -> 40+16*S Q<=12*ka -> first_date ka+j<=Q ->
 exact_high ka (exitPay ka Q j).
Proof.
 intros K H L. rewrite <-(mark_out ka Q j K). apply class_full;[lia|apply written_band;lia|].
 exact (proj2 (marker_class ka (S Q) j K ltac:(lia)) ltac:(lia)).
Qed.
End Line.
End lin3h15_e505_turn.

Module lin3h15_e504_ok.
Import Znumtheory lin3h15_base.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
Section Line.
Context {LINE_ : Line}.
Definition clean ka := 2*first_date ka.
End Line.
End lin3h15_e504_ok.

Module lin3h15_e505_survive.
Import lin3e503_land lin3e503_direct lin3e223_place lin3e38_fin lin3e259_index lin3e505_clock lin3e504_age lin3h15_base lin3h15_e504_hist
 lin3h15_e504_update lin3h15_e505_pay lin3h15_e505_turn.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
Lemma present Q d : d<=Q -> (Q-d<=lin3e259_index.markerAt 2 Q <-> Q<=2*d+1).
Proof.
 intro H. pose proof (Nat.div_mod (Q+1) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (Q+1) 2 ltac:(lia)). unfold lin3e259_index.markerAt. lia.
Qed.
Lemma last_date Q G a b m :
 lin3h15_e505_clock.ordinary Q (m,G,a,b) ->
 (forall d, Q=2*d+1 <-> (exists g, a=Some g) /\ d=Q-m).
Proof.
 intros [P D] d. unfold lin3e257_forget.phaseR,lin3e259_index.clockAt in P. unfold lin3e257_forget.markers,lin3e259_index.markerAt in D.
 pose proof (Nat.div_mod Q 4 ltac:(lia)). pose proof (Nat.div_mod (Q+1) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (Q+1) 2 ltac:(lia)).
 destruct a as [g|],b;split.
 all: try (intros [[x E] F]; first [discriminate|lia]).
 all: intro Hs;try lia.
 all: split;[eauto|lia].
Qed.
Section Line.
Context {LINE_ : Line}.
Local Notation written_value := (@lin3h15_e504_hist.written_value LINE_).
Local Notation mark_out := (@lin3h15_e505_pay.mark_out LINE_).
Definition atAge ka Q d := aged ka (Q-d) (due ka d).
Definition oldTests ka Q :=
 forall d, d<first_date ka -> d<=Q<=2*d+1 ->
 full_land (upperP ka) (Z.to_N (atAge ka Q d)) /\
 (Q=2*d+1 -> merge_test (upperP ka) (D02K ka) (atAge ka Q d)).
Lemma written_exit ka Q j : 6<=ka -> j<=Q ->
 exitPay ka Q j=atAge ka Q (Q-j).
Proof.
 intros K J. rewrite <-mark_out by exact K. unfold mark. rewrite written_value by lia.
 unfold old,atAge. replace (Q-(Q-j)) with j by lia.
 replace (S Q-S j) with (Q-j) by lia. reflexivity.
Qed.
Theorem old_exact ka Q v : 6<=ka -> ordinary Q v ->
 (legacy ka Q v <-> oldTests ka Q).
Proof.
 destruct v as [[[m G] a] b]. intros K O.
 pose proof (old_enough Q _ O) as B. change (m<=Q) in B.
 pose proof (proj2 O) as L. change (m=markerAt 2 Q) in L.
 split.
 - intros [A R] d D [I J].
   assert (M:Q-d<=m) by (rewrite L;apply (proj2 (present Q d I));exact J).
   replace (atAge ka Q d) with (exitPay ka Q (Q-d)) by
     (rewrite written_exit by lia;replace (Q-(Q-d)) with d by lia;reflexivity).
   split;[apply A;lia|]. intro H.
   destruct (proj1 (last_date Q G a b m O d) H) as ([g E] & F).
   subst a. replace (Q-d) with m by lia. apply R. lia.
 - intros A. split.
   + intros j J T. rewrite written_exit by lia. assert (E:Q-j<=Q<=2*(Q-j)+1) by
      (split;[lia|apply (proj1 (present Q (Q-j) ltac:(lia)));lia]).
     exact (proj1 (A (Q-j) ltac:(lia) E)).
   + destruct a as [g|];[|exact I]. intro T. rewrite written_exit by lia.
     assert (Y:Q=2*(Q-m)+1) by
      (apply (proj2 (last_date Q G (Some g) b m O (Q-m)));split;[eauto|reflexivity]).
     exact (proj2 (A (Q-m) ltac:(lia) ltac:(lia)) Y).
Qed.
End Line.
End lin3h15_e505_survive.

Module lin3h15_e506_prefix.
Import lin3e503_land lin3e503_direct lin3e223_place lin3e38_fin lin3h15_base lin3h15_e504_ok lin3h15_e505_survive.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
Section Line.
Context {LINE_ : Line}.
Definition paymentChecks ka :=
 let T:=first_date ka in
 forall d, d<T ->
 (forall Q, d<=Q<=2*d+1 -> full_land (upperP ka) (Z.to_N (atAge ka Q d))) /\
 merge_test (upperP ka) (D02K ka) (atAge ka (2*d+1) d).
Theorem payments_iff ka :
 paymentChecks ka <-> forall Q, Q<clean ka -> oldTests ka Q.
Proof.
 unfold paymentChecks,clean. split.
 - intros A Q H d D B. destruct (A d D) as (P & M).
   split;[exact (P Q B)|intros ->;exact M].
 - intros A d H. split.
   + intros Q W. exact (proj1 (A Q ltac:(lia) d H W)).
   + exact (proj2 (A (2*d+1) ltac:(lia) d H ltac:(lia)) eq_refl).
Qed.
End Line.
End lin3h15_e506_prefix.

Module lin3h16_e511_scale.
Import lin3e27_geo lin3e508_dist lin3e508_size lin3e510_size lin3e93_sweep lin3h15_base.
Local Open Scope Z_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Definition spanT d := (20-2*lineOg+8*d)%nat.
Definition weight d j := 273537564925*muL lam2^Z.of_nat j * factorY (10-lineOg+4*d) (5-lineOg+2*d).
Definition baseA d j := 640+87*weight d j.
Definition baseB d j := 3200+30*weight d j.
Lemma weight_bound d j : (j<=S d)%nat ->
 1<=weight d j /\ 65536*weight d j<=p4 (widthR (spanT d)).
Proof.
 pose proof origin_range as OR_.
 intro J. destruct (factor_size (10-lineOg+4*d) (5-lineOg+2*d) ltac:(lia)) as (L & U).
 assert (P:1<=muL lam2^Z.of_nat j<=p4 (19*j)).
 { split.
   - pose proof (Z.pow_pos_nonneg (muL lam2) (Z.of_nat j) ltac:(unfold muL,lam2;lia) ltac:(lia)). lia.
   - rewrite p4_eq,Nat2Z.inj_mul,Z.pow_mul_r by lia.
     apply Z.pow_le_mono_l;unfold muL,lam2;lia. }
 unfold weight. split;[nia|].
 apply Z.le_trans with (p4 (19+19*j+(8*(10-lineOg+4*d)+12))).
 - rewrite (quad_plus (19+19*j)),(quad_plus 19). change (p4 19) with 274877906944.
   pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 (19*j)) (Z.lt_le_incl _ _ (quad_pos _)) U).
   nia.
 - apply quad_le. unfold spanT,widthR. lia.
Qed.
Lemma weight_shape d j : (15|weight d j) /\ (p4 (spanT d)|weight d j).
Proof.
 pose proof origin_range as OR_.
 unfold weight,factorY. split.
 - exists (54707512985*muL lam2^Z.of_nat j*(493*1021^Z.of_nat (5-lineOg+2*d-2)*p4 (2*(10-lineOg+4*d)+5))). ring.
 - replace (2*(10-lineOg+4*d)+5)%nat with (5+spanT d)%nat by (unfold spanT;lia).
   rewrite (quad_plus 5). exists (273537564925*muL lam2^Z.of_nat j*(1479*1021^Z.of_nat (5-lineOg+2*d-2)*p4 5)). ring.
Qed.
End Line.
End lin3h16_e511_scale.

Module lin3h16_e511_rem.
Import lin3e35_kap lin3e27_geo lin3e38_k2 lin3e508_size lin3e495_res lin3e495_class lin3e227_relay lin3e374_dates lin3e504_age lin3e93_sweep
 lin3h15_base lin3h15_e504_hist lin3h16_e511_scale.
Local Open Scope Z_scope.
Local Opaque kap2K.
Definition fixedFee ka := 5960*lin3e93_sweep.p4 ka+115.
Lemma subtraction u v f g a b p :
 15*u= -f-g+p*a -> 15*(lin3e27_geo.lam2*u+v)= -f-lin3e27_geo.lam2*g+p*b ->
 15*v=(lin3e27_geo.lam2-1)*f+p*(b-lin3e27_geo.lam2*a).
Proof. unfold lin3e27_geo.lam2. intros A B. ring_simplify in B. ring_simplify. lia. Qed.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Local Notation dated_indices := (@lin3h15_base.dated_indices LINE_).
Local Notation due_step := (@lin3h15_e504_hist.due_step LINE_).
Definition comp ka d j := (87+30*p4 ka)*weight d j.
Lemma pay_base ka d w :
 (6<=ka)%nat -> (2*w<=P0K ka)%nat ->
 exists z,15*due ka d= -fixedFee ka-comp ka d 0+p4 w*z.
Proof.
 pose proof origin_range as OR_.
 intros K B. unfold due,remB,balanceAt. destruct (dated_indices d) as [I J].
 replace (indexB irr 2 d) with (20-3*lineOg+8*d)%nat by lia.
 replace (waitB irr 2 d) with (3-lineOg+2*d)%nat by lia.
 destruct (upper_low ka (20-3*lineOg+8*d) (3-lineOg+2*d) w ltac:(lia) B ltac:(unfold shift_exp;lia)) as [z E].
 rewrite (splitY ka (20-3*lineOg+8*d) (10-lineOg+4*d) (2+(3-lineOg+2*d)) ltac:(clear - OR_;lia) ltac:(clear - OR_;lia)) in E.
 exists z. unfold fixedFee,comp,weight. change (muL lam2^Z.of_nat 0) with 1.
 replace (2+(3-lineOg+2*d))%nat with (5-lineOg+2*d)%nat in * by lia.
 rewrite E. ring.
Qed.
Lemma double_rate ka : comp ka 1 0=lam2*comp ka 0 0.
Proof.
 pose proof origin_range as [OR1 _]. unfold comp,weight. assert (C:(lineOg=0 \/ lineOg=1)%nat) by lia. destruct C as [C|C];rewrite C;[change (factorY (10-0+4*1) (5-0+2*1)) with (lam2*factorY (10-0+4*0) (5-0+2*0))|change (factorY (10-1+4*1) (5-1+2*1)) with (lam2*factorY (10-1+4*0) (5-1+2*0))];ring.
Qed.
Lemma fee_mod ka w : (6<=ka)%nat -> (2*w<=P0K ka)%nat ->
 exists z, 15*kap2K ka=(lam2-1)*fixedFee ka+p4 w*z.
Proof.
 intros K B. destruct (pay_base ka 0 w K B) as [a A].
 destruct (pay_base ka 1 w K B) as [b F].
 rewrite double_rate,(due_step ka 0 K) in F. exists (b-lam2*a).
 exact (subtraction _ _ _ _ _ _ _ A F).
Qed.
Theorem paid_low ka d j w :
 (6<=ka)%nat -> (2*w<=P0K ka)%nat ->
 exists z,15*aged ka j (due ka d)= -fixedFee ka-comp ka d j+p4 w*z.
Proof.
 intros K B. destruct (fee_mod ka w K B) as [a A].
 induction j as [|j IH];[exact (pay_base ka d w K B)|].
 destruct IH as [z E]. exists (muL lam2*z+4*a).
 change (15*(muL lam2*aged ka j (due ka d)+4*kap2K ka)=
    -fixedFee ka-comp ka d (S j)+p4 w*(muL lam2*z+4*a)).
 assert (H:comp ka d (S j)=muL lam2*comp ka d j)
   by (unfold comp,weight;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;ring).
 rewrite H. unfold muL,lam2 in *. ring_simplify in A. ring_simplify. lia.
Qed.
End Line.
End lin3h16_e511_rem.

Module lin3e511_rem.
Local Open Scope nat_scope.
Notation comp := (@lin3h16_e511_rem.comp false).
Notation pay_base := (@lin3h16_e511_rem.pay_base false).
Notation fee_mod := (@lin3h16_e511_rem.fee_mod false).
Notation paid_low := (@lin3h16_e511_rem.paid_low false).
Notation fixedFee := lin3h16_e511_rem.fixedFee.
End lin3e511_rem.

Module lin3x03_pay.
Import lin3e35_kap lin3e508_dist lin3e510_size lin3e511_top lin3e83_law lin3e92_crossz lin3e504_age lin3e9_inv lin3e20_zone lin3e223_place
 lin3e481_width lin3e493_match lin3e511_rem lin3e35_hcr lin3e498_cross lin3e511_win lin3e511_test lin3e93_sweep lin3e503_class lin3e503_high
 lin3h15_base lin3h15_e504_hist lin3h15_e504_band lin3h15_e506_prefix lin3h16_e511_scale lin3h16_e511_rem.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Lemma high_value ka h x :
 (6<=ka)%nat -> (h<=lin3e223_place.upperP ka)%nat -> 4*Z.of_N x+4<lin3e93_sweep.p4 h ->
 let P:=lin3e223_place.upperP ka in let c:=(-3*Z.of_nat P-5-Z.of_N x) mod lin3e9_inv.mZ h in
 Z.to_N ((lin3e9_unit.AP P+4-(c-3)) mod lin3e9_inv.mZ h)=x.
Proof.
 intros K H X P c. fold P in H.
 pose proof (lin3e38_sz.AP_R P (lin3e38_sz.regP2 ka ltac:(lia))) as A.
 pose proof (lin3e35_hcr.pow4_L P) as D.
 assert (G:(lin3e9_inv.mZ h|4^Z.of_nat (S P))) by (unfold lin3e9_inv.mZ;apply lin3e92_wok.pow_div92;lia).
 destruct G as [z G].
 replace (lin3e9_unit.AP P+4-(c-3)) with (lin3e9_unit.AP P+7-c) by ring.
 unfold c. rewrite Zminus_mod_idemp_r.
 replace (lin3e9_unit.AP P+7-(-3*Z.of_nat P-5-Z.of_N x)) with (Z.of_N x+2*z*lin3e9_inv.mZ h)
    by (ring_simplify;lia).
 rewrite Z.mod_add by (pose proof (lin3e9_inv.mZ_pos h);lia).
 rewrite Z.mod_small;[apply N2Z.id|unfold lin3e9_inv.mZ;rewrite <-lin3e93_sweep.p4_eq,lin3e508_dist.quad_step;lia].
Qed.
Lemma high_debit ka h x :
 4*Z.of_N x+4<lin3e93_sweep.p4 h ->
 let P:=lin3e223_place.upperP ka in let c:=(-3*Z.of_nat P-5-Z.of_N x) mod lin3e9_inv.mZ h in
 Z.to_N ((lin3e38_fin.D02K ka+4*c) mod 4^Z.of_nat (S (S h)))=
 (4^N.of_nat (S (S h))-(4*x+4))%N.
Proof.
 intros X P c. set (M:=4^Z.of_nat (S (S h))).
 assert (E:M=4*lin3e9_inv.mZ h) by (unfold M,lin3e9_inv.mZ;rewrite (Nat2Z.inj_succ (S h)),Z.pow_succ_r by lia;reflexivity).
 assert (U:M=16*lin3e93_sweep.p4 h) by (unfold M;rewrite <-lin3e93_sweep.p4_eq,!lin3e508_dist.quad_step;ring).
 assert (V:Z.of_N (4*x+4)=4*Z.of_N x+4) by (rewrite N2Z.inj_add,N2Z.inj_mul;reflexivity).
 apply N2Z.inj. rewrite Z2N.id by (apply Z.mod_pos_bound;lia).
 rewrite N2Z.inj_sub by (apply N2Z.inj_le;rewrite lin3e481_width.radix_Z,lin3e93_sweep.p4_eq;fold M;lia).
 rewrite lin3e481_width.radix_Z,lin3e93_sweep.p4_eq,V. fold M. unfold c,lin3e38_fin.D02K. fold (lin3e223_place.upperP ka) P.
 pose proof (lin3e9_inv.mZ_pos h).
 rewrite E,<- (Z.mul_mod_distr_l _ _ 4) by lia. rewrite Zplus_mod_idemp_r. rewrite <-E.
 replace (12*Z.of_nat P+16+4*(-3*Z.of_nat P-5-Z.of_N x)) with
   (M-(4*Z.of_N x+4)+(-1)*M) by ring.
 rewrite Z.mod_add by (clear - H M P U X;lia). apply Z.mod_small. lia.
Qed.
Lemma upper_level ka : (3<=ka)%nat -> 3*Z.of_nat (lin3e223_place.upperP ka)=184*lin3e93_sweep.p4 ka-40.
Proof.
 intro K. pose proof (lin3e35_hcr.lK_Z ka ltac:(lia)). rewrite <-lin3e93_sweep.p4_eq in H.
 unfold lin3e223_place.upperP,lin3e20_zone.Pnx,lin3e35_kap.PK,lin3e35_kap.P0K. lia.
Qed.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Lemma small_upper ka d j : (spanT d<=ka)%nat -> (j<=S d)%nat ->
 let r:=widthR (spanT d) in let h:=(ka+r-1)%nat in
 exists x:N, 15*Z.of_N x=baseA d j+p4 ka*baseB d j /\
 4*Z.of_N x+4<p4 h /\ (x mod 256=128)%N /\ lin3s7_blk.okW (lin3s7_blk.lowW x h).
Proof.
 pose proof origin_range as OR_.
 intros K J r h. set (t:=spanT d) in *.
 assert (D:(18<=t)%nat) by (unfold t,spanT;lia).
 destruct (weight_shape d j) as [[a E] [b F]]. fold t in F.
 pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L.
 set (x:=256+640*Z.of_N (lK ka)+a*(87+30*p4 ka)).
 assert (A:15*x=baseA d j+p4 ka*baseB d j).
 { unfold baseA,baseB,x. rewrite E. ring_simplify. lia. }
 destruct (weight_bound d j J) as [B U]. fold t r in U.
 assert (V:640<=baseA d j /\ 32*baseA d j<=p4 r /\ 3200<=baseB d j /\ 32*baseB d j<=p4 r)
   by (unfold baseA,baseB;lia).
 pose proof (quad_pos ka).
 assert (X:Z.of_N (Z.to_N x)=x) by (rewrite Z2N.id by (clear - A H V r x;nia);reflexivity).
 exists (Z.to_N x). rewrite X. split;[exact A|]. split.
 - assert (M:p4 ka*p4 r=4*p4 h) by
     (rewrite <-quad_plus,<-quad_step;f_equal;unfold h,r,widthR;lia).
   clear - A H V M. nia.
 - apply (upper_credit _ t ka r (baseA d j));try lia.
   + unfold r,widthR. lia.
   + exact (room_t t ltac:(clear - D t;lia)).
   + exists (87*b+p4 (ka-t)*baseB d j).
     rewrite X,A. unfold baseA. rewrite F.
     replace (p4 ka) with (p4 t*p4 (ka-t)) by (rewrite <-quad_plus;f_equal;lia).
     ring.
   + intros [v N]. unfold baseA in N. lia.
   + exists (baseB d j). rewrite X. exact A.
Qed.
Lemma upper_room ka d : (spanT d<=ka)%nat ->
 let h:=(ka+widthR (spanT d)-1)%nat in let P:=upperP ka in
 (4<=h /\ 2*S h<=P0K ka /\ 2*h+h+2<=P)%nat /\
 (4*N.of_nat (2*P+1)+7<=4^N.of_nat h)%N.
Proof.
 pose proof origin_range as OR_.
 intros D h P. assert (K:(18<=ka)%nat) by (unfold spanT in *;lia).
 split.
 - pose proof (pK_big ka ltac:(lia)). unfold P,upperP,Pnx,PK,pK,h,widthR in *. lia.
 - pose proof (upper_level ka ltac:(lia)) as E. fold P in E.
   pose proof (quad_le (ka+5) h ltac:(unfold h,widthR;lia)) as V.
   rewrite quad_plus in V. change (p4 5) with 1024 in V.
   pose proof (quad_pos ka). rewrite <-(radix_Z h) in V. lia.
Qed.
Theorem upper_residue_price ka d j h x :
 (6<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 15*Z.of_N x=baseA d j+p4 ka*baseB d j ->
 aged ka j (due ka d) mod mZ h=
 (-3*Z.of_nat (upperP ka)-5-Z.of_N x) mod mZ h.
Proof.
 intros K W A. destruct (paid_low ka d j (S h) K W) as [z E].
 pose proof (upper_level ka ltac:(lia)) as L.
 rewrite (p4_eq (S h)) in E. fold (mZ h) in E.
 unfold fixedFee,comp in E. unfold baseA,baseB in A.
 apply (cancel15 _ _ _ (-z)).
 ring_simplify in E. ring_simplify in A. ring_simplify. nia.
Qed.
Theorem full_window ka d j :
 (spanT d<=ka)%nat -> (j<=S d)%nat ->
 let h:=(ka+widthR (spanT d)-1)%nat in
 highWindow ka h h (aged ka j (due ka d) mod mZ h).
Proof.
 pose proof origin_range as OR_.
 intros D J h.
 assert (K:(6<=ka)%nat) by (unfold spanT in *;lia).
 destruct (upper_room ka d D) as ((H & W & P) & G). fold h in H,W,P,G.
 destruct (small_upper ka d j D J) as (x & A & X & F & O). fold h in X,O.
 rewrite (upper_residue_price ka d j h x K W A).
 assert (B:(4*x+4<4^N.of_nat h)%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_add,N2Z.inj_mul,radix_Z. exact X. }
 split.
 - apply (landing_upper (upperP ka) h _ x ltac:(lia) G);try assumption.
   + rewrite mod_mZ_4. pose proof (N.div_mod x 256 ltac:(lia)) as L. rewrite F in L.
     unfold upperP,Pnx. clear - L. rewrite Z.mod_eq by lia.
     generalize (PK ka). intro n. lia.
   + exact (high_value ka h x K ltac:(lia) X).
   + clear - B. lia.
 - rewrite (high_debit ka h x X). exact (merge_upper _ h h x ltac:(lia) P G B F O).
Qed.
Theorem paid_age ka d j : (spanT d<=ka)%nat -> (j<=S d)%nat ->
 exact_high ka (aged ka j (due ka d)).
Proof.
 pose proof origin_range as OR_.
 intros D J. pose proof (full_window ka d j D J) as W.
 unfold spanT in D. refine (cert_full ka _ _ _ _ ltac:(lia) _ eq_refl W).
 apply aged_band;lia.
Qed.
Theorem line_payments ka : (18<=ka)%nat -> (irr=false -> 20<=ka)%nat -> paymentChecks ka.
Proof.
 intros K0 K1 d D. unfold first_date,lin3h05_origin.first_dateO in D.
 assert (L:(spanT d<=ka)%nat).
 { unfold spanT,lineOg. pose proof (Nat.Div0.mul_div_le (2*lin3e368_origin.origin irr+(ka-12)) 8). destruct irr;cbn [lin3e368_origin.origin] in *;lia. }
 split.
 - intros Q H. exact (proj1 (paid_age ka d (Q-d) L ltac:(lia))).
 - exact (proj2 (paid_age ka d (2*d+1-d) L ltac:(lia))).
Qed.
End Line.
Theorem origin_payments ka : @paymentChecks true ka.
Proof.
 destruct (le_dec 18 ka) as [K|K];[apply line_payments;[exact K|discriminate]|].
 intros d D. exfalso. rewrite (@mature_first true ka ltac:(right;lia) ltac:(lia)) in D. lia.
Qed.
Theorem every_payments {LINE_:Line} ka : (6<=ka)%nat -> paymentChecks ka.
Proof.
 intro K. destruct LINE_ eqn:E;[exact (origin_payments ka)|].
 destruct (le_dec 20 ka) as [T|T];[exact (@line_payments false ka ltac:(lia) (fun _=>T))|].
 intros d D. exfalso. rewrite (@mature_first false ka (or_introl eq_refl) ltac:(lia)) in D. lia.
Qed.
End lin3x03_pay.

Module lin3h15_e525_depth.
Import lin3e223_place lin3e227_relay lin3e525_tick lin3h15_base.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.c2K lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e38_k2.kap2K lin3e504_age.aged lin3h15_e504_hist.due
 lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD balanceAt.
Section Line.
Context {LINE_ : Line}.
Fixpoint bills ka Q q z z' : Prop :=
 match q with
 | O=>z=z'
 | S p=>exists t, Rise (upperP ka) (balanceAt ka (20-3*lineOg+8*Q) (3-lineOg+2*Q)) z t /\
                   bills ka (S Q) p t z'
 end.
End Line.
End lin3h15_e525_depth.

Module lin3e505_pay.
Local Open Scope nat_scope.
Notation exitPay := (@lin3h15_e505_pay.exitPay false).
Notation mark_out := (@lin3h15_e505_pay.mark_out false).
Notation last_out := (@lin3h15_e505_pay.last_out false).
End lin3e505_pay.

Module lin3e506_pre.
Import lin3e506_move.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
Definition lowGate ka Q := stripeGate ka (20+8*Q+8) (S (S (3+2*Q))).
End lin3e506_pre.

Module lin3e506_prefix.
Import lin3e503_land lin3e503_direct lin3e223_place lin3e38_fin lin3e502_date lin3e506_pre.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
Definition lowerChecks ka := forall Q, Q<first_date ka -> lowGate ka Q.
End lin3e506_prefix.

Module lin3h16_e507_bit.
Import lin3e27_geo lin3e38_k2 lin3e374_dates lin3e227_relay lin3e495_class lin3e495_res lin3e35_kap lin3e504_age lin3e93_sweep lin3h15_base
 lin3h15_e504_hist.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque c2K kap2K.
Definition sizeZ ka := 184*((lin3e93_sweep.p4 ka-1)/3)+48.
Lemma size_value ka : (3<=ka)%nat -> Z.of_nat (lin3e223_place.upperP ka)=sizeZ ka.
Proof.
 intro K. unfold sizeZ. rewrite lin3e93_sweep.p4_eq. fold (lin3e83_law.uK ka). rewrite lin3e92_crossz.uK_l by lia.
 unfold lin3e223_place.upperP,lin3e20_zone.Pnx,lin3e35_kap.PK,lin3e35_kap.P0K. lia.
Qed.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Local Notation dated_indices := (@lin3h15_base.dated_indices LINE_).
Local Notation due_step := (@lin3h15_e504_hist.due_step LINE_).
Definition lowPay ka Q w := upper_res ka (20-3*lineOg+8*Q) (3-lineOg+2*Q) w.
Definition lowK ka w := lowPay ka 1 w-lam2*lowPay ka 0 w.
Definition lowAge ka d j w :=
 Nat.iter j (fun r=>muL lam2*r+4*lowK ka w) (lowPay ka d w).
Lemma due_mod ka Q w : (6<=ka)%nat -> (2*w<=P0K ka)%nat ->
 due ka Q mod p4 w=lowPay ka Q w.
Proof.
 pose proof origin_range as OR_.
 intros K B. unfold due,remB,balanceAt,lowPay. destruct (dated_indices Q) as (A & F).
 replace (indexB irr 2 Q) with (20-3*lineOg+8*Q)%nat by lia.
 replace (waitB irr 2 Q) with (3-lineOg+2*Q)%nat by lia.
 apply upper_residue;[lia|exact B|unfold shift_exp;lia].
Qed.
Local Opaque balanceAt.
Lemma k_mod ka w : (6<=ka)%nat -> (2*w<=P0K ka)%nat ->
 kap2K ka mod p4 w=lowK ka w mod p4 w.
Proof.
 intros K B. unfold lowK. rewrite <-!(due_mod ka _ w K B).
 rewrite Zminus_mod_idemp_l,<-Zminus_mod_idemp_r,Zmult_mod_idemp_r,Zminus_mod_idemp_r.
 rewrite (due_step ka 0 K). f_equal. ring.
Qed.
Theorem age_mod ka d j w : (6<=ka)%nat -> (2*w<=P0K ka)%nat ->
 aged ka j (due ka d) mod p4 w=lowAge ka d j w mod p4 w.
Proof.
 intros K B. induction j as [|j IH].
 - change (due ka d mod p4 w=lowPay ka d w mod p4 w).
   rewrite <-(due_mod ka d w K B). rewrite Zmod_mod. reflexivity.
 - change ((muL lam2*aged ka j (due ka d)+4*kap2K ka) mod p4 w=
     (muL lam2*lowAge ka d j w+4*lowK ka w) mod p4 w).
   rewrite Zplus_mod,<- (Zmult_mod_idemp_r (aged ka j (due ka d))),
      <-(Zmult_mod_idemp_r (kap2K ka)),IH,(k_mod ka w K B).
   rewrite !Zmult_mod_idemp_r,<-Zplus_mod. reflexivity.
Qed.
End Line.
End lin3h16_e507_bit.

Module lin3e507_bit.
Local Open Scope nat_scope.
Notation sizeZ := lin3h16_e507_bit.sizeZ.
Notation size_value := lin3h16_e507_bit.size_value.
End lin3e507_bit.

Module lin3h16_e507_bill.
Import lin3e20_zone lin3e28_cert lin3e223_place lin3e35_kap lin3e229_hit lin3e482_checkwin lin3e224_cross lin3e504_age lin3e507_bit lin3e93_sweep
 lin3h15_base lin3h15_e504_hist lin3h16_e507_bit.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.c2K lin3e38_k2.kap2K lin3e227_relay.balanceAt.
Lemma hit_low P w b c u :
 (w<=P)%nat ->
 lin3e229_hit.hitY P b c u mod lin3e93_sweep.p4 w=(-15*Z.of_nat P-26-b-4*c) mod lin3e93_sweep.p4 w.
Proof.
 intro W. unfold lin3e229_hit.hitY. rewrite lin3e93_sweep.p4_eq.
 replace (4^Z.of_nat P) with (4^(Z.of_nat P-Z.of_nat w)*4^Z.of_nat w)
   by (rewrite <-Z.pow_add_r by lia;f_equal;lia).
 replace (4^(Z.of_nat P-Z.of_nat w)*4^Z.of_nat w*(32+128*(u-b))-15*Z.of_nat P-26-b-4*c)
   with ((-15*Z.of_nat P-26-b-4*c)+(4^(Z.of_nat P-Z.of_nat w)*(32+128*(u-b)))*4^Z.of_nat w)
   by ring.
 rewrite Z.mod_add by (apply Z.pow_nonzero;lia). reflexivity.
Qed.
Lemma combine_mod y a b x z m :
 a mod m=x mod m -> b mod m=z mod m ->
 (y-a-4*b) mod m=(y-x-4*z) mod m.
Proof.
 intros E F. rewrite Zminus_mod,(Zminus_mod y a),<-(Zmult_mod_idemp_r b),E,F.
 rewrite Zmult_mod_idemp_r,<-(Zminus_mod y x),<-Zminus_mod. reflexivity.
Qed.
Section Line.
Context {LINE_ : Line}.
Local Notation age_mod := (@lin3h16_e507_bit.age_mod LINE_).
Definition charge ka d w :=
 (-15*sizeZ ka-26-lowAge ka d (S d) w-4*lowAge ka (S d) (S d) w) mod p4 w.
Definition realHit ka d u :=
 hitY (upperP ka) (aged ka (S d) (due ka d)) (aged ka (S d) (due ka (S d))) u.
Theorem charge_value ka d w u : (6<=ka)%nat -> (2*w<=P0K ka)%nat ->
 realHit ka d u mod p4 w=charge ka d w.
Proof.
 intros K W. unfold realHit,charge. rewrite hit_low by (unfold upperP,Pnx,PK;lia).
 rewrite size_value by lia. apply combine_mod;apply age_mod;assumption.
Qed.
Definition accepts ka d a h k :=
 wquick (Z.to_N (2*sizeZ ka+4)) a h k (Z.to_N (charge ka d (S h))).
Theorem charge_window ka d a h k u :
 (6<=ka)%nat -> (2*S h<=P0K ka)%nat -> 0<=realHit ka d u ->
 winC (qHigh ka) a h k (Z.to_N (realHit ka d u) mod 4^N.of_nat (S h))=accepts ka d a h k.
Proof.
 intros K H R. unfold accepts. rewrite numeric_width.
 assert (A:N.of_nat (qHigh ka)=Z.to_N (2*sizeZ ka+4)).
 { rewrite <-size_value by lia. unfold qHigh. lia. }
 rewrite A. f_equal. rewrite <-(charge_value ka d _ u K H),p4_eq.
 apply N2Z.inj. rewrite N2Z.inj_mod,N2Z.inj_pow,nat_N_Z,Z2N.id by exact R.
 rewrite Z2N.id;[reflexivity|apply Z.mod_pos_bound;apply Z.pow_pos_nonneg;lia].
Qed.
End Line.
End lin3h16_e507_bill.

Module lin3e507_bill.
Local Open Scope nat_scope.
Notation charge := (@lin3h16_e507_bill.charge false).
Notation realHit := (@lin3h16_e507_bill.realHit false).
Notation charge_value := (@lin3h16_e507_bill.charge_value false).
Notation accepts := (@lin3h16_e507_bill.accepts false).
Notation charge_window := (@lin3h16_e507_bill.charge_window false).
Notation hit_low := lin3h16_e507_bill.hit_low.
End lin3e507_bill.

Module lin3e511_price.
Local Open Scope nat_scope.
Notation upper_level := lin3x03_pay.upper_level.
End lin3e511_price.

Module lin3h16_e512_hit.
Import lin3e35_kap lin3e27_geo lin3e508_dist lin3e508_size lin3e510_size lin3e9_inv lin3e20_zone lin3e223_place lin3e493_match lin3e511_price
 lin3e507_bill lin3e93_sweep lin3h15_base lin3h16_e507_bill lin3h16_e511_scale lin3h16_e511_rem.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Lemma combine_hit P U W b c m z t :
 3*P=184*U-40 ->
 15*b= -(5960*U+115)-(87+30*U)*W+m*z ->
 15*c= -(5960*U+115)-lin3e27_geo.lam2*((87+30*U)*W)+m*t ->
 15*(-15*P-26-b-4*c)=3185+87*((1+4*lin3e27_geo.lam2)*W)+
 U*(16000+30*((1+4*lin3e27_geo.lam2)*W))+m*(-z-4*t).
Proof.
 unfold lin3e27_geo.lam2. intros L B C. ring_simplify in B. ring_simplify in C. ring_simplify. lia.
Qed.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Local Notation charge_value := (@lin3h16_e507_bill.charge_value LINE_).
Local Notation paid_low := (@lin3h16_e511_rem.paid_low LINE_).
Definition raised d := (1+4*lam2)*weight d (S d).
Definition carryA d := 3185+87*raised d.
Definition carryB d := 16000+30*raised d.
Definition height d := (widthR (spanT d)+24)%nat.
Lemma factor_next d :
 factorY (10-lineOg+4*S d) (5-lineOg+2*S d)=lam2*factorY (10-lineOg+4*d) (5-lineOg+2*d).
Proof.
 pose proof origin_range as OR_.
 unfold factorY.
 replace (5-lineOg+2*S d-2)%nat with (2+(5-lineOg+2*d-2))%nat by lia.
 replace (2*(10-lineOg+4*S d)+5)%nat with (8+(2*(10-lineOg+4*d)+5))%nat by lia.
 rewrite (quad_plus 8),Nat2Z.inj_add,Z.pow_add_r by lia.
 change (1021^Z.of_nat 2) with 1042441. change (p4 8) with 65536. unfold lam2. ring.
Qed.
Lemma comp_next ka d j : comp ka (S d) j=lam2*comp ka d j.
Proof. unfold comp,weight. rewrite factor_next. ring. Qed.
Theorem carry_residue ka d w y :
 (6<=ka)%nat -> (2*w<=P0K ka)%nat ->
 15*y=carryA d+p4 ka*carryB d ->
 charge ka d w=y mod p4 w.
Proof.
 intros K W Y.
 destruct (paid_low ka d (S d) w K W) as [z B].
 destruct (paid_low ka (S d) (S d) w K W) as [t C]. rewrite comp_next in C.
 pose proof (combine_hit _ _ (weight d (S d)) _ _ _ _ _ (upper_level ka ltac:(lia)) B C) as H.
 fold (raised d) (carryA d) (carryB d) in H.
 rewrite <-Y in H. rewrite <-(charge_value ka d w 0 K W).
 unfold realHit. rewrite hit_low by (unfold upperP,Pnx,PK;lia).
 destruct w as [|w].
 - change (p4 0) with 1. rewrite !Z.mod_1_r. reflexivity.
 - rewrite p4_eq. apply (cancel15 _ _ _ (z+4*t)).
   rewrite p4_eq in H. unfold mZ. ring_simplify in H. ring_simplify. lia.
Qed.
End Line.
End lin3h16_e512_hit.

Module lin3e511_scale.
Local Open Scope nat_scope.
Notation spanT := (@lin3h16_e511_scale.spanT false).
Notation weight := (@lin3h16_e511_scale.weight false).
Notation weight_bound := (@lin3h16_e511_scale.weight_bound false).
Notation weight_shape := (@lin3h16_e511_scale.weight_shape false).
End lin3e511_scale.

Module lin3h17_e516_origin.
Import lin3e504_age lin3h15_base lin3h15_e504_hist lin3h15_e505_pay lin3h15_e505_survive.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e38_k2.kap2K aged
 lin3e223_place.upperP due.
Section Line.
Context {LINE_ : Line}.
Local Notation written_exit := (@lin3h15_e505_survive.written_exit LINE_).
Lemma rise_mark ka d j : (6<=ka)%nat ->
 exitPay ka (j+d) j=aged ka j (due ka d).
Proof.
 intro K. rewrite written_exit by lia. unfold atAge.
 replace (j+d-j)%nat with d by lia. replace (j+d-d)%nat with j by lia. reflexivity.
Qed.
End Line.
End lin3h17_e516_origin.

Module lin3e512_hit.
Local Open Scope nat_scope.
Notation carryA := (@lin3h16_e512_hit.carryA false).
Notation carryB := (@lin3h16_e512_hit.carryB false).
Notation height := (@lin3h16_e512_hit.height false).
Notation comp_next := (@lin3h16_e512_hit.comp_next false).
Notation carry_residue := (@lin3h16_e512_hit.carry_residue false).
Notation combine_hit := lin3h16_e512_hit.combine_hit.
End lin3e512_hit.
