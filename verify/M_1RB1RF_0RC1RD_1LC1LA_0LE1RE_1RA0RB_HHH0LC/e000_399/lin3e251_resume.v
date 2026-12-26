From BusyCoq Require BB62 TM.
From L3 Require lin3e36_res.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3s3_ret lin3e20_asc lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_relay lin3e230_loop lin3e236_turns lin3e236_back lin3e237_affine.
Import ListNotations.
From L3 Require Import lin3e238_cross lin3e241_size lin3e221_loop lin3e237_cycle lin3e242_step lin3e229_test lin3e236_stack lin3e243_place lin3e223_cycle lin3e228_loop lin3e243_affine lin3e243_range lin3e244_cap lin3e244_loop lin3e245_last lin3e245_test lin3e230_enter lin3e245_fire lin3e245_rise lin3e38_up lin3e236_deposit lin3e229_hit lin3e223_place lin3e251_deposit lin3e250_gaps lin3e250_reset lin3e9_ret lin3e9_inv lin3e236_push lin3e251_action lin3e230_cost lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition offers4 ka d z a Rt (post:N->list run->Prop) :=
 forall g gf rho m s inc,
 z=(rsOf z,topSix ka,Some g,Some gf) ->
 measured4 ka (frontLast ka d z) g rho m s inc ->
 (Z.of_nat a<=2*thirdGap (front3 ka) gf)%Z ->
 exists R, post (deposit s m inc) R /\
 accepts4 ka s (inc+m)%N (Z.to_N (thirdGap (front3 ka) gf)) Rt R.
Theorem resume_again n N k i t m l Rt r h j0 z a w w' c j post :
 let ka:=level n in let b:=thrice fourMore k in
 let u:=thrice nextEight i in let e:=thrice twoExtra t in
 let d:=shift3 ka j0 r in
 lin3e36_res.i0K ka+3<=2*b -> u+16=2*b+1 -> 2*fourMore b<=N ->
 window ka u e j -> S j0<=h -> length (rsOf z)+j0<=h -> series3 ka r h ->
 aligned3 ka d z -> passes3 ka w' d z -> offers4 ka d z a Rt post ->
 rise4 ka N k i t m l Rt d z a w c ->
 exists R a' dst, post a' R /\
 (p4 (fourthSize ka)<=2*Z.of_N (a'-2))%Z /\
 (p4 (odd4 n)<=Z.of_nat (N.to_nat a'))%Z /\
 c -[tm]->+ dst /\
 Stack3 n N (fourMore b) (nextEight u) (twoExtra e) (S (S m)) l R r h (S j0)
   (reset3 ka d (rsOf z) a') dst.
Proof.
 intros ka b u e d I J K W H Size F Al Test Act
   (rs & y & Len & Ne & Ready & Sync & Pass & g & gf & p & x & Bs & rho & m0 &
    s & inc & h0 & hf & Bs' & rho' & m' & s' & inc' & E & C & L & T & M & Y0 &
    (_ & D & _ & S0a & Eq) & Z0 & L' & T' & M' & Y' & ->).
 set (st:=triple ka i t rs y) in *.
 set (rs':=after3 ka i t rs y).
 pose proof (proj1 (cycle_values ka i t rs y ltac:(unfold ka,level;lia) Ne Ready)) as X.
 change (last rs' 0%Z=next3 ka (last rs 0%Z)) in X.
 fold ka st in E. unfold passesU in Pass. rewrite E in Pass.
 destruct Pass as (_ & Limit & _). rewrite <-E in Limit.
 destruct (deposit_room n _ _ _ _ _ _ (proj1 M) Limit) as (Gate & _ & Cap).
 destruct Ready as (_ & _ & _ & HA & Fit).
 set (a0:=deposit s m0 inc) in *.
 assert (Ka:3<=ka) by (unfold ka,level;lia).
 pose proof (series_cap ka r h j0 (rsOf z) F Size) as B.
 pose proof (Act h0 hf rho' m' s' inc' Z0 M' Y') as (R & Post & Take).
 set (a':=deposit s' m' inc') in *.
 assert (Price:(2*hitValue (front3 ka) (frontLast ka d z) (Z.of_N h0)<=5*4^Z.of_nat (even4 ka))%Z).
 { unfold passes3 in Test. rewrite Z0 in Test. rewrite Z0. exact (proj1 (proj2 Test)). }
 destruct (fourth_room n _ _ _ _ _ _ (proj1 M') Price) as (V & A1 & U).
 pose proof (proj1 (reset3_ok ka d z a' Ka Al B (F _ H) U)) as Next.
 set (z':=reset3 ka d (rsOf z) a').
 pose proof (gaps_reset3 ka d (rsOf z) s (inc+m0)%N Bs' a' R L') as Gap.
 destruct (Take (relayLeft ka N b u e l) (Bs'++Bs) ltac:(apply Forall_app;auto))
   as (extra & v & R0 & Ge & V0 & G0 & Path).
 unfold upAt in Path. rewrite btoks_app,ls_app3 in Path. rewrite app_assoc in Path.
 assert (GE:ge2 (extra++Bs')) by (apply Forall_app;auto).
 destruct (stacked_loop n N b u e l st p x Bs a0 (runsZ (front3 ka) (zone3 ka z') R) j
    (extra++Bs') v R0 I J K W HA Fit C L T GE V0
    ltac:(rewrite gapsR_app,G0;exact Gap) Cap) as
    (Len0 & _ & mid & dst & token & _ & Run & Walk & Loop0).
 rewrite as_fresh in Len0,Loop0.
 exists R,a',dst. split;[exact Post|]. split;[exact V|]. split;[exact A1|].
 split;[exact (progress_trans _ _ _ _ Path (progress_trans _ _ _ _ Run Walk))|].
 split;[exact F|]. split;[exact Next|].
 exists rs',a0. assert (Len':length rs'=S (S m)) by
   (rewrite <-Len; exact (eq_trans Len0 (triple_length _ _ _ _ _))).
 split;[exact Len'|]. split;[intro A;rewrite A in Len';discriminate|].
 split;[exact Gate|]. rewrite X.
 replace (Z.of_nat (N.to_nat a0-2)) with (Z.of_N a0-2)%Z by (unfold a0,deposit,bigToken;lia).
 exact (conj S0a (conj (Eq Sync) Loop0)).
Qed.
