From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e228_loop lin3e257_budget lin3e257_measured lin3e258_forecast lin3e261_birth lin3e281_clear lin3e283_scheme lin3e283_test lin3e287_test lin3e299_loose lin3e300_plan lin3e315_run lin3e316_place lin3e316_wide lin3e336_rows lin3e368_opening lin3e374_dates lin3e386_fund lin3e388_link lin3e38_lvl lin3e38_up lin3e390_depth lin3e390_guard lin3e391_column lin3e409_rows lin3e419_tune lin3e41_tow lin3e420_clock lin3e423_amount lin3e428_rows lin3e429_six lin3e437_six lin3e441_six lin3e444_six lin3e454_base lin3e454_limit lin3e465_bounds lin3e465_dated lin3e465_save lin3e465_two lin3r_rules.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvl lin3e41_tow lin3e221_loop lin3e368_opening lin3e386_fund lin3e257_budget lin3e258_forecast lin3e283_scheme lin3e287_test lin3e390_depth lin3e228_loop lin3e374_dates lin3e388_link lin3e390_guard lin3e391_column lin3e409_rows lin3e281_clear lin3e257_measured lin3e20_zone lin3e261_birth lin3e283_test lin3e38_up lin3e419_tune lin3e420_clock lin3e423_amount lin3e428_rows lin3e429_six lin3e299_loose lin3e300_plan lin3e316_wide lin3e437_six lin3e316_place lin3e315_run lin3e441_six lin3e444_six lin3e454_base.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque bottomSix.
From L3 Require Import lin3e454_limit lin3e465_save lin3e465_dated lin3e465_two lin3e465_bounds lin3e336_rows lin3e38_lvl.
Local Open Scope nat_scope.
Definition from795 n p w j base :=
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 let ds:=descriptors 3 D in let h:=height (threeD ka 3) (returnSize n) p in
 exists R v u src dst,
 let prev:=outputB 3 D ka irr fourMode 24 144 (brief (seedRow (D 3) u)) 191 in
 let top:=empty_top prev v in let out:=outputB 3 D ka irr fourMode 24 336 top 255 in
 let r:=remB ka irr 24 591 in
 let x:=column_input 3 D fourMode 591 r in let a:=forecast (D 3) x out in
 let Q:=Pnx (dP (D 3)) in
 offer_band h u /\ capped_bare ds h v R /\ missing_reserve (D 3) (x,out) /\
 let high:=reset_top (D 3) x out in let tail:=runsZ Q [loose Q a] R in
 c0 -[tm]->+ src /\ DatedBoth n irr bottomSix tail ds 24 fourMode 592 high src /\
 let current:=outputB 3 D ka irr fourMode 24 592 high 203 in
 ~canPay ds (D 4) fourMode 795 (remB ka irr 24 795) current /\
 c0 -[tm]->+ dst /\
 DatedBoth n irr bottomSix tail ds 24 fourMode 795 (outputB 3 D ka irr fourMode 24 592 high 203) dst /\
 let e:=secondD ka in let money:=remB ka irr 24 795 in
 exists es low st ts,
 row_tail 3 D=e::es /\ length low=1 /\ rows_at ds fourMode 795 money current=low++st::ts /\
 length (rsOf st)=103 /\ length (rsOf (remaining st j))=103-j /\
 base=behind e es st ts j tail.
Definition recorded800 n p w b j :=
 let ka:=level n in let irr:=branch n in let e:=secondD ka in
 exists R base dst, from795 n p w b base /\ c0 -[tm]->+ dst /\ two_rows (dP e) j b R base /\
 DatedBoth n irr bottomSix R [lowD ka 3] 24 fourMode 800 (reset800 n) dst.
Local Opaque outputB lin3e316_turn.changed remB rows_at scheduled lin3e443_wide.ready_prefix reset_top lin3e257_gate.scaleR lin3e313_peel.next_cash place_guard.
Theorem record_visits n p w b j chunks idx wait :
 let ka:=level n in let irr:=branch n in let e:=secondD ka in
 1<=dP e -> residues e -> pay_band e (secondR n) b -> pay_band e (returnCash n) j ->
 0<b<=103 -> place_guard e (secondR n) b ->
 second_offer n -> 0<j<=b -> place_guard e (returnCash n) j ->
 window ka (indexB irr 24 799) (waitB irr 24 799) 23 ->
 at_solo_stop n p w b chunks idx wait -> recorded800 n p w b j.
Proof.
 intros ka irr e Pos Res Lo Hi Bound Guard [Pay Out] J G W (_ & _ & _ & R & v & u & src & dst &
    Offer & Train & Gap & Run & Start & Fail & Path & End & es & low & st & ts & last &
    E & L & Rows & Size & Rest & Move & Next & Last & Miss & final & P & T).
 assert (K:3<=ka) by (unfold ka,level;lia).
 set (D:=payTable ka w).
 pose proof (four_ready ka w K) as H.
 assert (V:wide e) by exact (wide_middle ka (ka+7) (ka+8) 3 K).
 change (e::[D 2;D 3]=e::es) in E. injection E as Eq. subst es.
 assert (B:0<b<=length (rsOf st)) by (rewrite Size;exact Bound).
 pose proof (saved_payment n irr bottomSix _ 3 e [D 2;D 3] 24 fourMode 795 _ dst low st ts b
     H V End L Rows B Guard) as Ready.
 pose proof (proj1 (proj2 H)) as C.
 destruct (return_paid n irr bottomSix _ 3 24 fourMode 799 (soloTop n) final 23 e (secondR n) _ b j
    ltac:(lia) eq_refl (proj1 (proj2 (proj2 H))) (proj2 (proj2 (proj2 C))) V (proj1 C) Pay Out
    Pos (regPL ka 2 K) Res Ready Lo Hi J G W (span_room n irr 24 799 23 1 W ltac:(lia)) T) as (tail & dest & Go & New & At).
 exists tail. eexists. exists dest. split;[|exact (conj (progress_trans _ _ _ _ P Go) (conj New At))].
 exists R,v,u,src,dst.
 refine (conj Offer (conj Train (conj Gap (conj Run (conj Start (conj Fail
   (conj Path (conj End _)))))))).
 exists [D 2;D 3],low,st,ts.
 exact (conj eq_refl (conj L (conj Rows (conj Size (conj Rest eq_refl))))).
Qed.
Local Opaque at_solo_stop second_offer.
