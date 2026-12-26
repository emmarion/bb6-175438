From BusyCoq Require BB62 TM.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e227_relay lin3e223_cycle lin3e223_place lin3e221_loop lin3e38_up lin3e236_turns lin3e229_test lin3e137_cnt lin3e368_origin lin3e20_asc lin3e20_zone lin3e9_ret lin3e230_loop lin3e36_res lin3r_rules lin3e236_deposit lin3e230_enter lin3e237_cycle lin3e238_cross lin3e241_size lin3e256_join lin3e244_cap lin3e243_place lin3e243_affine lin3e243_range lin3e378_visit lin3e245_fire lin3e245_last lin3e245_test lin3e237_amount lin3e237_affine lin3e242_step lin3e250_gaps lin3e250_reset lin3c9_glue lin3e9_inv lin3e245_rise lin3e251_deposit lin3e251_resume lin3e236_push.
Import ListNotations.
From L3 Require Import lin3e229_hit lin3e382_walk lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem action_both n irr k i t m l Rt r h j0 z a w w' c post :
 let ka:=level n in let u:=thrice nextEight i in let e:=thrice twoExtra t in
 let d:=shift3 ka j0 r in let left:=restAt ka irr (cntA (S n) irr) k l in
 i0K ka+4<=firstIndex irr k -> relayIndex irr k u -> 2*fourMore k<=cntA (S n) irr ->
 window ka u e 2 -> S j0<=h -> length (rsOf z)+j0<=h -> series3 ka r h ->
 aligned3 ka d z -> passes3 ka w' d z -> offers4 ka d z a Rt post ->
 rise4 ka 0 0 i t m left Rt d z a w c ->
 exists R a' xs w0 dst, post a' R /\
 (p4 (fourthSize ka)<=2*Z.of_N (a'-2))%Z /\
 (p4 (odd4 n)<=Z.of_nat (N.to_nat a'))%Z /\
 budget3 ka (last xs 0%Z)=shift3 ka (S (S j0)) r /\
 length xs=S (S m) /\ c -[tm]->+ dst /\
 paired n irr (fourMore k) (fourth nextEight i) (fourth twoExtra t) l R xs w0
    (shift3 ka (S j0) r) (reset3 ka d (rsOf z) a') dst.
Proof.
 intros ka u e d left I0 Id K W H Size F Al Test Act
   (rs & y & Len & Ne & Ready & Sync & Pass & g & gf & p & x & Bs & rho & m0 &
    s & inc & h0 & hf & Bs' & rho' & m' & s' & inc' & E & C & L & T & M & Y0 &
    (Signed & D & Amount & S0a & Eq) & Z0 & L' & T' & M' & Y' & ->).
 set (st:=triple ka i t rs y) in *.
 set (rs':=after3 ka i t rs y).
 pose proof (proj1 (cycle_values ka i t rs y ltac:(unfold ka,level;lia) Ne Ready)) as X.
 change (last rs' 0%Z=next3 ka (last rs 0%Z)) in X.
 fold ka st in E. unfold passesU in Pass. rewrite E in Pass.
 destruct Pass as (_ & Limit & _). rewrite <-E in Limit.
 destruct (deposit_room n _ _ _ _ _ _ (proj1 M) Limit) as (_ & Gate & Cap).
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
 destruct (Take (relayLeft ka 0 0 u e left) (Bs'++Bs) ltac:(apply Forall_app;auto))
   as (extra & v & R0 & Ge & V0 & G0 & Path).
 unfold upAt in Path. rewrite btoks_app,lin3c9_glue.ls_app in Path. rewrite app_assoc in Path.
 assert (GE:ge2 (extra++Bs')) by (apply Forall_app;auto).
 destruct (walk_action n irr k u e l st p x Bs a0 (runsZ (front3 ka) (zone3 ka z') R)
   (extra++Bs') v R0 I0 Id K W HA Fit C L T GE V0
   ltac:(rewrite gapsR_app,G0;exact Gap) Cap) as (Count & dst & Walk & _ & Aligned' & Rel).
 assert (Len':length rs'=S (S m)) by
   (rewrite <-Len; exact (eq_trans Count (triple_length _ _ _ _ _))).
 assert (Ne':rs'<>[]) by (intro A;rewrite A in Len';discriminate).
 assert (BV:Z.of_nat (N.to_nat a0-2)=(Z.of_N a0-2)%Z) by (unfold a0,deposit,bigToken;lia).
 assert (Sync':synced ka (last rs' 0%Z) (Z.of_nat (N.to_nat a0-2))) by (rewrite X,BV;exact S0a).
 assert (Sig':(15*shift3 ka (S j0) r=signed3 ka (last rs' 0%Z) (Z.of_nat (N.to_nat a0-2)))%Z).
 { rewrite X,BV. symmetry. exact (signed_step _ _ _ _ _ Sync Signed Amount). }
 exists R,a',rs',(N.to_nat a0),dst.
 split;[exact Post|]. split;[exact V|]. split;[exact A1|]. split.
 { rewrite X,budget_next by exact Ka.
   rewrite <-(previous3 ka _ a0 ltac:(unfold a0,deposit,bigToken;lia) Amount).
   rewrite BV, (Eq Sync). reflexivity. }
 split;[exact Len'|].
 split;[exact (progress_trans _ _ _ _ Path Walk)|]. split;[exact Ne'|]. split;[exact Gate|].
 split;[exact Sync'|]. split;[rewrite X,BV;exact (Eq Sync)|]. split;[exact Next|].
 split;[|exact (conj Aligned' Rel)].
 exact (ready_link ka 3 rs' _ _ _ Ne' (proj1 Aligned') (proj1 Next) Sync' Sig' Next
    (proj2 (proj2 (proj1 (F _ H))))).
Qed.
